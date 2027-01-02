import Matrix
import UnifiedOpening
open Lvm6 Lvm6.Whir Lvm6.Inner4Ary Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Whir
open Packed674.Unified
namespace Trial
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def check (c : Config) (A D B : Nat) : Bool :=
  let pl := [(15,7,7,373500,List.replicate 7 (1024,717072,370819)),
             (9,c.h-9,6,A,List.replicate 6 (512,D,B))]
  let n := 2^c.h
  let L := Lvm6.Params17B.jl n (A-6) 517
  let query := fun h a q g => decide (2048 * (a-1)^q * 2^128 ≤ 1895 * 2^g * (2^h)^q)
  levelCheckB pl 0 foldNeedInner4 && levelCheckB pl 1 foldNeedInner4 &&
    decide (2048*foldNeedInner4 ≤ 1895*2^16) &&
    decide (n*517 < (A-6)^2) &&
    decide (2048*(L*(L-1)/2)*15^2 ≤ 1895*2^128) &&
    decide (2048*(c.a+2)*L ≤ 1895*2^16) &&
    query 22 373500 c.a c.ga && query c.h A c.b c.gb &&
    Shape4.fsLenOK4W c.shape.levels headerBytes (items c.shape)
theorem candidates :
    check ⟨20,31,20,20,20,true,22,6⟩ 24162 200125 23322 = true ∧
    check ⟨21,31,19,20,16,true,22,6⟩ 34166 305528 32984 = true ∧
    check ⟨19,31,22,20,20,true,22,6⟩ 17086 136648 16486 = true := by decide +kernel
set_option maxHeartbeats 100000
theorem linear_fp (k r : Nat) (s : List E2) (x : K) :
    fpV k r s x =
    ((((List.range (2^k)).map (fun i => (i, novelAt i x))) ++
     ((List.range r).map (fun i => (2^k+i, normVanishingAt k x * novelAt i x)))).map
       (fun (p : Nat × K) => s.getD p.1 0 * algebraMap K E2 p.2)).sum := by
  have dist (a : E2) (l : List E2) : a * l.sum = (l.map (a * ·)).sum := by
    induction l with
    | nil => simp
    | cons h t ih => rw [List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
  simp only [fpV, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    map_mul, dist]
  apply congrArg (_ + ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  ac_rfl
theorem col_factor (x : E2) (w : K) :
    1 + (x * algebraMap K E2 w + x) = 1 + algebraMap K E2 (1+w) * x := by
  rw [map_add,map_one,add_mul,one_mul]
  ac_rfl
theorem slot (x j : Nat) :
    ((x >>> (2*j)) % 4) =
    (x >>> (2*j)) % 2 + 2 * ((x >>> (2*j+1)) % 2) := by
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 1]
  omega
end Trial
namespace Trial
open RecursionFast
theorem chain_count (H : ByteArray → Digest) (n x : Nat) :
    ((chain n x).queries H).length = n ∧ ((chain n x).run H).length = n+1 := by
  induction n generalizing x with
  | zero => simp [chain,OProg.queries,OProg.run]
  | succ n ih =>
    simp only [chain,OProg.queries,OProg.queries_bind,OProg.run,OProg.run_bind,
      List.append_nil,List.length_cons]
    exact ⟨congrArg Nat.succ (ih _).1,congrArg Nat.succ (ih _).2⟩
theorem reveal_bound (H : ByteArray → Digest) (ga gb na nb : Nat) (wire : ByteArray) :
    ((reveal ga gb na nb wire).queries H).length ≤ (na-1)+(nb-1) := by
  unfold reveal
  split
  · simp [OProg.queries]
  · simp only [OProg.queries_bind,OProg.queries,List.append_nil,List.length_append,
      (chain_count H _ _).1, le_refl]
theorem more :
    check ⟨20,32,21,17,14,true,22,6⟩ 24162 200125 23322 = true ∧
    check ⟨20,31,21,20,14,true,22,6⟩ 24162 200125 23322 = true ∧
    check ⟨18,31,25,20,18,true,22,6⟩ 12084 91085 11657 = true := by decide +kernel
end Trial
namespace Trial
def splitWord (g lo hi : Nat) := lo + hi*2^(192-g)
theorem restore_word {g lo hi : Nat} (h : lo < 2^(192-g)) :
    splitWord g lo hi % 2^(192-g) + splitWord g lo hi / 2^(192-g) * 2^192 =
      lo + hi*2^192 := by
  unfold splitWord
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h, Nat.zero_add]
theorem width {g lo hi : Nat} (hg : g ≤ 64) (hl : lo < 2^(192-g)) (hh : hi < 2^64) :
    splitWord g lo hi < 2^(256-g) := by
  rw [show 256-g = 64+(192-g) by omega,pow_add]
  exact lt_of_lt_of_le (by unfold splitWord; rw [Nat.succ_mul]; omega :
    splitWord g lo hi < hi.succ * 2^(192-g)) (Nat.mul_le_mul_right _ hh)
theorem substitute {Z W : Type} (lift : W → Z) (proj : Z → W)
    (Q : Z → Prop) (R : W → Prop)
    (rows : ∀ w, R w ↔ Q (lift w)) (pivots : ∀ z, Q z → lift (proj z) = z) :
    (∀ w, R w → Q (lift w)) ∧ (∀ z, Q z → R (proj z)) := by
  exact ⟨fun w => (rows w).mp, fun z h => (rows _).mpr (by rw [pivots z h]; exact h)⟩
theorem nine_columns (i : Nat) (h : i < 144*4096) :
    i / 65536 < 9 ∧ i % 65536 / 2 < 32768 ∧
    i / 65536 * 65536 + (i % 65536 / 2)*2 + i%2 = i := by omega
theorem bit_planes (j i : Nat) (hj : j < 13) (hi : i < 16384) :
    let b := 32*((i/2)%2)+13*(i%2)+j
    i/4 < 4096 ∧ b < 64 ∧ b%32%13 = j ∧
    4*(i/4) + 2*(b/32) + b%32/13 = i := by
  dsimp
  have h : 13*(i%2)+j < 32 := by omega
  rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (by decide : 0 < 32), Nat.div_eq_of_lt h, Nat.mul_add_div (by decide : 0 < 13), Nat.div_eq_of_lt hj]
  omega
end Trial
namespace Trial
theorem pair_roundtrip {ga gb a b u v : Nat}
    (ha : ga ≤ 64) (la : a < 2^(192-ga)) (lb : b < 2^(192-gb))
    (hu : u < 2^64) :
    unpack ga gb (pack ga gb (a + u*2^192) (b + v*2^192)) =
      (a + u*2^192, b + v*2^192) := by
  have strip (g l h : Nat) (hl : l < 2^(192-g)) :
      (l+h*2^192) % 2^(192-g) + (l+h*2^192) / 2^192 * 2^(192-g) =
      splitWord g l h := by
    have le : l < 2^192 := lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have mod : (l+h*2^192) % 2^(192-g) = l := by
      conv_lhs =>
        arg 1
        rw [show (2:Nat)^192 = 2^(192-g)*2^(192-(192-g)) by rw [← pow_add, Nat.add_sub_of_le (Nat.sub_le _ _)],
          Nat.mul_comm (2^(192-g)), ← Nat.mul_assoc]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
    rw [mod, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt le, Nat.zero_add]
    rfl
  unfold unpack pack
  dsimp only
  have w := width ha la hu
  rw [strip _ _ _ la, strip _ _ _ lb, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt w, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt w,
      Nat.zero_add, restore_word la, restore_word lb]
end Trial
theorem Trial.extra_opening :
    2048 * 264999^28 * 2^128 ≤ 1895 * 2^17 * (2^22)^28 ∧
    2048 * 30 * Lvm6.Params17B.jl (2^20) 24132 516 ≤ 1895*2^16 := by decide +kernel
theorem Trial.halfLength :
    24832 / 2 / 8 = 1552 ∧ 32768 / 2 / 8 = 2048 ∧
    16 * (24832 / 2) * 2 = 97 * 4096 ∧
    16 * (32768 / 2) * 2 = 128 * 4096 ∧
    588777 - 97 * 4096 = 191465 ∧ 588777 - 128 * 4096 = 64489 ∧
    (144 * 2048 + 12415) / 12416 = 24 ∧
    (144 * 2048 + 16383) / 16384 = 18 ∧
    15 * 16384 * 2 = 120 * 4096 ∧
    15 * 12416 * 2 = 90 * 4096 + 3840 := by decide +kernel
theorem Trial.eightFull :
    (2^18 : Nat) / 2^3 = 32768 ∧ 32768 / 2^4 = 2048 ∧
    2048 / 2^4 = 128 ∧ 8 * 32768 * 2 = 128 * 4096 ∧
    5 * 25 * 2560 ≤ 79 * 4096 ∧ 450 * 17 ≤ 2 * 4096 ∧
    26519 + 597 ≤ 7 * 4096 ∧ 154331 ≤ 38 * 4096 ∧
    128 * 4096 - ((79+2+7+1)*4096 + 154331) = 5413 := by decide +kernel
theorem Trial.pivot {a x rhs : K} (ha : a ≠ 0) (h : a*x = rhs) :
    a⁻¹ * rhs = x := by rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
