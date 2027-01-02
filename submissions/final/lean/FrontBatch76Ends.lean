import Recover76
import OpeningTrace76Past
namespace Trial.Entry
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Inner4Ary Packed674
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace ChainEnds
private def le (xs : List UInt8) := xs.foldr (fun x n => x.toNat + 256*n) 0
private theorem get_le (xs : List UInt8) (i : Nat) (hi : i < xs.length) :
    (le xs >>> (8*i)).toUInt8 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have bound : x.toNat < 256 := x.toNat_lt
    change ((x.toNat + 256 * le xs) >>> (8*i)).toUInt8 = _
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.shiftRight_zero,List.getElem_cons_zero]
      apply UInt8.toNat_inj.mp
      change (x.toNat + 256 * le xs) % 256 = x.toNat
      omega
    | succ i =>
      have div : (x.toNat + 256 * le xs) / 256 = le xs := by omega
      rw [List.getElem_cons_succ,← ih i (by simpa using hi),Nat.mul_succ,
        Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_add,mul_comm (2^(8*i)),
        ← Nat.div_div_eq_div_mul,show 2^8 = (256 : Nat) by decide,div]
theorem bytes_size (n x : Nat) : (Trial.bytes n x).size = n := by
  simp [Trial.bytes,ByteArray.size]
theorem bytes_exact (d : Digest) :
    Trial.bytes 32 (number ⟨d.toArray⟩) = digestBytes d := by
  apply ByteArray.ext
  apply Array.ext
  · rw [show (Trial.bytes 32 _).data.size = 32 from bytes_size _ _]
    exact d.size_toArray.symm
  intro i hi hj
  have bound : i < d.toArray.toList.length := by simpa using (show i < d.toArray.size from hj)
  have eq : number ⟨d.toArray⟩ = le d.toArray.toList := by
    simp [number,le]
  simp only [Trial.bytes,digestBytes,Array.getElem_map,Array.getElem_range,eq,get_le _ _ bound,
    Array.getElem_toList]
def Mentioned (pre : Log) (v : ByteArray) : Prop :=
  ∃ q a, (q,a) ∈ pre ∧ ∀ d, v = digestBytes d → InWins d q
theorem earlier {pre tail : Log} {d : Digest} {q : ByteArray}
    (clean : ¬FullBad (pre ++ tail)) (mem : (q,d) ∈ pre ++ tail)
    (visible : Mentioned pre (digestBytes d)) : (q,d) ∈ pre := by
  obtain ⟨r,a,m,h⟩ := visible
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,hj,b⟩ := List.mem_iff_getElem.mp mem
  by_cases lt : j < pre.length
  · exact List.mem_iff_getElem.mpr ⟨j,lt,by rw [List.getElem_append_left lt] at b; exact b⟩
  apply False.elim
  apply clean
  right; right
  refine ⟨i,j,by omega,hj,?_⟩
  rw [b,List.getElem_append_left hi,e]
  exact h _ rfl
theorem replay {pre tail : Log} {n x : Nat} {xs : List Nat}
    (clean : ¬FullBad (pre ++ tail))
    (ok : follow (pre ++ tail) n x = some xs)
    (visible : Mentioned pre (Trial.bytes 32 xs.toArray[n]!)) :
    follow pre n x = some xs ∧ xs.head? = some x ∧
    (n ≠ 0 → ∃ d, (Trial.bytes 32 x,d) ∈ pre) := by
  induction n generalizing x xs with
  | zero =>
    simp [follow] at ok
    subst xs
    exact ⟨rfl,rfl,by simp⟩
  | succ n ih =>
    simp only [follow,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨d,hd,ys,hy,hx⟩ := ok
    change some (x::ys) = some xs at hx
    cases hx
    have mem := Opening.Trace.Route.first_mem hd
    have vis : Mentioned pre (Trial.bytes 32 ys.toArray[n]!) := by
      simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
        List.getElem?_cons_succ] using visible
    obtain ⟨run,head,old⟩ := ih hy vis
    have early : (Trial.bytes 32 x,d) ∈ pre := by
      apply earlier clean mem
      cases n with
      | zero =>
        simp only [follow,Option.some.injEq] at hy
        subst ys
        change Mentioned pre (Trial.bytes 32 (number ⟨d.toArray⟩)) at vis
        rwa [bytes_exact] at vis
      | succ n =>
        obtain ⟨r,hr⟩ := old (by omega)
        rw [bytes_exact] at hr
        refine ⟨_,r,hr,fun y eq => ?_⟩
        rw [eq]
        have size : (digestBytes y).size = 32 := y.size_toArray
        refine ⟨by rw [size]; decide,0,mem_refOffsets_zero _,by omega,?_⟩
        simpa using (Whir4Ext.Transcript.win_digestBytes_append y ByteArray.empty).symm
    have hpre : firstAnswer pre (Trial.bytes 32 x) = some d := by
      unfold firstAnswer at hd ⊢
      have ex : (pre.find? (fun e => decide (e.1 = Trial.bytes 32 x))).isSome := by
        exact List.find?_isSome.mpr ⟨_,early,by simp⟩
      rw [List.find?_append] at hd
      cases h : pre.find? (fun e => decide (e.1 = Trial.bytes 32 x)) with
      | none => simp [h] at ex
      | some v => rw [h] at hd; exact hd
    refine ⟨?_,rfl,fun _ => ⟨d,early⟩⟩
    simp [follow,hpre,run]
theorem shown (pre : Log) (start rest : ByteArray) (d : Digest) (v : ByteArray)
    (len : v.size = 32) (off : start.size = 160 ∨ start.size = 192)
    (small : rest.size ≤ 32)
    (mem : (start ++ v ++ rest,d) ∈ pre) : Mentioned pre v := by
  refine ⟨_,d,mem,fun y eq => ?_⟩
  subst v
  have n : (start ++ digestBytes y ++ rest).size = start.size + 32 + rest.size := by
    rw [ByteArray.size_append,ByteArray.size_append,len]
  refine ⟨by unfold queryCap; omega,start.size,?_,by omega,?_⟩
  · rcases off with h|h <;> simp [h,refOffsets]
  · have eq : win (start ++ digestBytes y ++ rest) start.size =
        win (digestBytes y ++ rest) 0 := by
      rw [ByteArray.append_assoc]
      simp only [win,FS.qb,ByteArray.data_append,Array.toList_append,List.drop_zero]
      rw [show start.size = start.data.toList.length by simp,List.drop_left]
    rw [eq,Whir4Ext.Transcript.win_digestBytes_append]
theorem visible {pre : Log} {d : Digest} {q : ByteArray} {a b : Array Nat}
    (size : q.size = 159) (mem : (bindEnds q a b,d) ∈ pre) :
    Mentioned pre (Trial.bytes 32 a[6]!) ∧ Mentioned pre (Trial.bytes 32 b[3]!) := by
  let base := q ++ ByteArray.mk #[0]
  have len : base.size = 160 := by unfold base; rw [ByteArray.size_append,size]; rfl
  constructor
  · exact shown pre base _ d _ (bytes_size _ _) (.inl len) (bytes_size 32 _).le mem
  · exact shown pre (base ++ Trial.bytes 32 a[6]!) .empty d _ (bytes_size _ _)
      (.inr (by rw [ByteArray.size_append,len,bytes_size])) (by decide)
      (by rw [ByteArray.append_empty]; exact mem)
theorem whole {pre tail : Log} {d : Digest} {q : ByteArray} {x y : Nat} {xs ys : List Nat}
    (size : q.size = 159) (mem : (bindEnds q xs.toArray ys.toArray,d) ∈ pre)
    (clean : ¬FullBad (pre ++ tail))
    (left : follow (pre ++ tail) 6 x = some xs)
    (right : follow (pre ++ tail) 3 y = some ys) :
    follow pre 6 x = some xs ∧ follow pre 3 y = some ys := by
  obtain ⟨a,b⟩ := visible size mem
  exact ⟨(replay clean left a).1,(replay clean right b).1⟩
end ChainEnds
end Trial.Entry
