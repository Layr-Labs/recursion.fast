import SparsePack024
import SharedPaths

namespace Packed674.Shared
open RecursionFast Lvm Lvm6 Lvm6.CompactB Machine Machine.Chain
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

private theorem pieces (π : Proof) (xs : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : ∀ i ∈ xs, f i + n ≤ π.size) :
    (concatBytes (xs.map (fun i => π.extract (f i) (f i+n)))).size = n*xs.length := by
  induction xs with
  | nil => simp [concatBytes]
  | cons i xs ih =>
    change (π.extract (f i) (f i+n) ++ concatBytes (xs.map _)).size = _
    rw [ByteArray.size_append,ByteArray.size_extract,ih (fun j hj => h j (by simp [hj])),
        List.length_cons,Nat.mul_succ]
    have := h i (by simp)
    omega

theorem spill_size (π : Proof) (hp : 20728 ≤ π.size) : (sparseSpill π).size = 1144 := by
  let moved := [4896,5048,5216,5416,5632,5864,5968,6072,10176,10344,10544,10760,
    10992,11096,11200,14280,14448,14648,14864,15096,17216]
  have h₁ := pieces π moved id 8 (fun i hi =>
    le_trans (show i + 8 ≤ 20728 from (show ∀ j ∈ moved, j + 8 ≤ 20728 by decide +kernel) i hi) hp)
  have h₂ := pieces π (List.range 15) (fun i => 6528+256*i) 64 (by
    intro i hi; have := Finset.mem_range.mp (by simpa using hi : i ∈ Finset.range 15); omega)
  simp only [show ∀ i : ℕ, 6528+256*i+64 = 6592+256*i by intro i; omega] at h₂
  rw [sparseSpill,ByteArray.size_append, ByteArray.size_append, h₂, List.length_range,
      ByteArray.size_extract]
  change (concatBytes (moved.map (fun i => π.extract (id i) (id i+8)))).size + _ + _ = _
  rw [h₁,show moved.length = 21 by decide]
  omega

theorem restored_size (π : Proof) (hp : 20728 ≤ π.size) :
    (sparseRestoreFast π).size = π.size+1144 := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π (by omega)
  have hu : (Chain.unpack π (8*6272+350,34)).size = 8 := by
    unfold Chain.unpack; split
    · rfl
    · apply inflateWord_size
  rw [sparseRestoreFast_eq]
  simp only [sparseRestore,sparseTail,ByteArray.size_append,ha,hb,hc,hu,spill_size π hp]
  simp only [ByteArray.size_extract]
  omega

theorem field_bytes (x : FE2) : (bytesE x).size = 16 := by
  rw [bytesE,ByteArray.size_append]
  change (FK.toBytes x.re).toArray.size + (FK.toBytes x.im).toArray.size = 16
  rw [Vector.size_toArray,Vector.size_toArray]

private def appendNine (out : ByteArray) (r : Array FE2) := Id.run do
  let mut dst := out
  for i in [:9] do
    dst := dst ++ bytesE r[64+i]!
  return dst

private theorem nine_size (out : ByteArray) (r : Array FE2) :
    (appendNine out r).size = out.size + 144 := by
  simp only [appendNine,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  change (((((((((out ++ bytesE r[64]!) ++ bytesE r[65]!) ++ bytesE r[66]!) ++
    bytesE r[67]!) ++ bytesE r[68]!) ++ bytesE r[69]!) ++ bytesE r[70]!) ++
    bytesE r[71]!) ++ bytesE r[72]!).size = _
  simp only [ByteArray.size_append,field_bytes]

theorem repair_size (π : Proof) (v : Array Digest) (hp : 20728 ≤ π.size) :
    (PolyPack.repair π v).1.size = π.size + 112 := by
  let p := Array.ofFn fun i : Fin 132 => readE π (15104+16*i.val)
  let r := PolyPack.fill9 (PolyPack.recoverSamples π v) p
  let stop := π.size-1144
  change (appendNine (π.extract 0 16128) r ++ π.extract 16272 stop ++
    π.extract 16160 16272 ++ π.extract stop π.size).size = _
  simp only [ByteArray.size_append,nine_size,ByteArray.size_extract,stop]
  omega

theorem total_size (raw : Proof) (v : Array Digest) (hp : 20728 ≤ raw.size) :
    (PolyPack.repair (sparseRestoreFast raw) v).1.size = raw.size + 1256 := by
  have h := restored_size raw hp
  rw [repair_size _ _ (by omega),h]

/-- The path condition here is the final cursor check of the opening verifier.
The three opening counts and their heap layouts remain explicit hypotheses. -/
theorem size_bound (raw : Proof) (v : Array Digest) (hp : 20728 ≤ raw.size)
    {i j k a b c : ℕ} (x : YukonRecord.Opened YukonRecord.t0 i a)
    (y : YukonRecord.Opened YukonRecord.t1 j b) (z : YukonRecord.Opened YukonRecord.t2 k c)
    (hi : i ≤ 16) (hj : j ≤ 12) (hk : k ≤ 9)
    (path : (8*Wire.pathStart+a+b+c+7)/8 = (PolyPack.repair (sparseRestoreFast raw) v).1.size) :
    raw.size = 18128 + (a+b+c+7)/8 ∧ raw.size ≤ 39152 ∧ raw.size < 39160 := by
  have := YukonRecord.paths x y z hi hj hk
  rw [total_size raw v hp] at path
  unfold Wire.pathStart at path
  omega
end Packed674.Shared
