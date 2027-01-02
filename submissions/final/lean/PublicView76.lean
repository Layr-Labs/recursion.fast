import PrivateHistory
import PublicRoute76
import FrontBatch76Unique
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine.Chain (Span piece draws)
open _root_.Trial.Entry _root_.Trial.Entry.Public
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
structure View (π front v : Proof) : Prop where
  hp : 13384 ≤ π.size
  hf : front.size = 4552
  seed : ∀ a b, 3864 ≤ a → a ≤ b → b ≤ 4016 →
    v.extract (a-3760) (b-3760) = π.extract a b
  body : ∀ a b, 120 ≤ a → a ≤ b → b ≤ 4552 →
    v.extract (a+136) (b+136) = front.extract a b
  disk : ∀ a b, 4016 ≤ a → a ≤ b → b ≤ 13384 →
    v.extract (a+672) (b+672) = π.extract a b
variable {L : Log} {vk c : Digest} {pi v : Proof} {d : Record76 L} {t : Checked}
def header (c : Digest) (pi : Proof) (p : PrefixData) :=
  boundSeed true c (pi.extract (pi.size-59) pi.size) p.left p.right
def Tape (c : Digest) (pi : Proof) (p : PrefixData) (v : Proof) :=
  ∃ pad : Proof, pad.size = 16192 - 14056 ∧
    v = PublicPrefix.tape (pi.extract 0 (pi.size-59)) ++ pad ++ header c pi p
theorem virtual_view {π front rest : Proof} (hp : 13384 ≤ π.size) (hf : front.size = 4552) :
    View π front (PublicPrefix.logical π front ++ rest) ∧ (PublicPrefix.logical π front).size = 14056 := by
  let a := Transport.zeros 104
  let b := π.extract 3864 4016
  let c := front.extract 120 4552
  let d := π.extract 4016 13384
  have ha : a.size = 104 := by simp [a,Transport.zeros,ByteArray.size]
  have hb : (a ++ b).size = 256 := by unfold b; rw [ByteArray.size_append,ha,ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 4688 := by unfold c; rw [ByteArray.size_append,hb,ByteArray.size_extract]; omega
  have hd : (a ++ b ++ c ++ d).size = 14056 := by unfold d; rw [ByteArray.size_append,hc,ByteArray.size_extract]; omega
  change View π front (a ++ b ++ c ++ d ++ rest) ∧ _
  refine ⟨⟨hp,hf,?_,?_,?_⟩,hd⟩
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),ha,
      show x-3760-104 = x-3864 by omega,show y-3760-104 = y-3864 by omega]
    exact SharedChain.extract_inside π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hb,
      show x+136-256 = x-120 by omega,show y+136-256 = y-120 by omega]
    exact SharedChain.extract_inside front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hc,
      show x+672-4688 = x-4016 by omega,show y+672-4688 = y-4016 by omega]
    exact SharedChain.extract_inside π _ _ _ _ lo xy hi (by omega)
theorem view (valid : d.Valid t vk c pi)
    (lay : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (tv : Tape c pi d.p v) :
    let w := pi.extract 0 (pi.size-59)
    View d.o.data d.f v ∧ piece v (16192,192) = header c pi d.p ∧
    piece v (104,40) = Initial.root w ++ _root_.Trial.bytes 8 (Initial.nonce w) ∧
    v.extract 144 256 = Initial.targets w := by
  unfold PublicPrefix.layout at lay
  split at lay
  · contradiction
  rename_i large
  simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt,ByteArray.size_extract] at large
  have big : 19638 ≤ pi.size := by omega
  rw [valid.transport,valid.hdr] at lay
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at lay
  obtain ⟨⟨⟨eq,_⟩,_⟩,⟨a,b⟩,c'⟩ := lay
  have f : d.f.size = 4552 := Opening.Trace.Route.FirstBatch.front_size valid.hdr
  obtain ⟨pad,hp,rfl⟩ := tv
  rw [eq]
  obtain ⟨hv,sz⟩ := virtual_view (rest := pad ++ header c pi d.p) c' f
  rw [← ByteArray.append_assoc] at hv
  refine ⟨hv,?_,(hv.seed 3864 3904 (by decide) (by decide) (by decide)).trans a,
    (hv.seed 3904 4016 (by decide) (by decide) (by decide)).trans b⟩
  have hx : (PublicPrefix.logical d.o.data d.f ++ pad).size = 16192 := by rw [ByteArray.size_append,hp,sz]
  have hw : (pi.extract (pi.size-59) pi.size).size = 59 := by
    rw [ByteArray.size_extract]
    omega
  have hs : (header c pi d.p).size = 192 := by
    have e := boundSeed_size true c zeroDigest _ hw d.p.left d.p.right
    rw [ByteArray.size_append] at e
    change 32 + (header c pi d.p).size = 224 at e
    omega
  unfold piece
  rw [ByteArray.extract_append_right_exact _ _ _ _ (by rw [hx]),hx]
  change (header c pi d.p).extract 0 192 = _
  rw [← hs,ByteArray.extract_zero_size]
end Packed674.Columns14.PublicChain
