import PackedDomainLog
import PackedBundle0312

section ScopeDomainBridge


namespace Packed674.Layer
open RecursionFast Lvm6.Balanced Lvm6.Balanced.DomainLog

theorem request_eq (l : Layer) (p : Nat) : l.domainQuery p = request l.idx (p/4) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [request, pushU64_data]
  simp only [domainQuery,ByteArray.data_append,Array.toList_append]
  cases l <;> rfl

theorem little_eq (d : Digest) (i : Nat) (hi : i+8 ≤ 32) :
    little ⟨d.toArray⟩ i 8 = Wire.le (Wire.bytes d) i 8 := by
  let a := Wire.bytes d
  have hs : a.size = 32 := d.size_toArray
  have step (j : Nat) (h : j < 8) :
      a[i+j]!.toNat * 256^j = ((a[i+j]?.getD 0).toNat <<< (8*j)) := by
    have hj : i+j < a.size := by omega
    rw [getElem!_pos a _ hj,getElem?_pos a _ hj,Option.getD_some,Nat.shiftLeft_eq,
      pow_mul,show (2 : Nat)^8 = 256 by decide]
  change little a i 8 = Wire.le a i 8
  rw [little_spec]
  simp only [littleRaw,Wire.le,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind]
  change [0,1,2,3,4,5,6,7].foldl (fun x j => x + a[i+j]!.toNat * 256^j) 0 =
    [0,1,2,3,4,5,6,7].foldl (fun x j => x + ((a[i+j]?.getD 0).toNat <<< (8*j))) 0
  simp only [List.foldl_cons,List.foldl_nil,step 0 (by decide),step 1 (by decide),
    step 2 (by decide),step 3 (by decide),step 4 (by decide),step 5 (by decide),
    step 6 (by decide),step 7 (by decide)]

theorem extract_point (c : Digest) (π : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c π log).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    (l : Layer) (j : Nat) (hj : j < l.count) :
    DomainLog.point (Wire.preOutput (scan l.idx) (extractorInput c π log)).M l.idx j =
      (l.point j).runLog log := by
  have hl : l.idx < 3 := by cases l <;> decide
  have hg : j/4 < groups l.idx := by
    cases l <;> simp [count,groups,idx] at hj ⊢ <;> omega
  rw [point_spec c π log hq ht hp hd hl hg,point,request_eq,OProg.runLog]
  unfold lookup
  cases log.find? (fun e => decide (e.1 = request l.idx (j/4))) with
  | none => rfl
  | some e => simp only [Option.bind_some,Option.map_some,OProg.runLog,
      little_eq e.2 (8*(j%4)) (by omega)]
end Packed674.Layer

end ScopeDomainBridge

section ScopeResourceCheck



namespace Packed674.Recovery
open Lvm.X Lvm6.Balanced.DomainLog

-- Each domain scan is a real XIR program derived from the previous BEEP entry.
theorem scans (t : Nat) :
    sizeIR (scan 0) + sizeIR (scan 1) + sizeIR (scan 2) = 564 ∧
    cost (scan 0) t + cost (scan 1) t + cost (scan 2) t ≤ 93 + 91*t := by
  obtain ⟨_,_,a,b⟩ := scan_static 0
  obtain ⟨_,_,c,d⟩ := scan_static 1
  obtain ⟨_,_,e,f⟩ := scan_static 2
  rw [a,c,e,b,d,f]
  omega

-- Conditional on the original per-lane bound. The packed machine still
-- needs its own layout proof for all 32 limbs of each received row.
def steps (i : Fin 3) : Nat :=
  let q := quota i
  37 + 28 * (2*(q+1)+2) + q*(112+244*(q+1))

theorem solve_estimate (work : Fin 3 → Nat)
    (bound : ∀ i, work i ≤ 32 * steps i) :
    work 0 + work 1 + work 2 ≤ 8424689845984 :=
  (Nat.add_le_add (Nat.add_le_add (bound 0) (bound 1)) (bound 2)).trans (by decide)
end Packed674.Recovery

end ScopeResourceCheck
