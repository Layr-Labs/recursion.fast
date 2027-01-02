import SmallCapsVerify
import MultiproofCodecSound
import SmallCapsSlices

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

def pathBytes : List Digest → ByteArray
  | [] => ByteArray.empty
  | d :: ds => digestBytes d ++ pathBytes ds

@[simp] theorem pathBytes_size (ds : List Digest) : (pathBytes ds).size = 32 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [pathBytes, ByteArray.size_append, ih]
    have sz : (digestBytes d).size = 32 := by simp [digestBytes, ByteArray.size]
    rw [sz, List.length_cons]
    omega

theorem pathBytes_fold (ds : List Digest) (start : ByteArray) :
    ds.foldl (fun b d => b ++ digestBytes d) start = start ++ pathBytes ds := by
  induction ds generalizing start with
  | nil => simp [pathBytes]
  | cons d ds ih =>
    simp only [List.foldl_cons, pathBytes, ih, ByteArray.append_assoc]

def record (p : Prefix) : ByteArray := p.row ++ pathBytes p.siblingsRev.reverse

def records : List Prefix → ByteArray
  | [] => ByteArray.empty
  | p :: ps => record p ++ records ps

theorem encodeOpenings_eq (ps : List Prefix) : encodeOpenings ps = records ps := by
  have fold (acc : ByteArray) : ps.foldl
      (fun acc p => p.toOpening.siblings.foldl (fun b d => b ++ digestBytes d) (acc ++ p.toOpening.row)) acc =
      acc ++ records ps := by
    induction ps generalizing acc with
    | nil => simp [records]
    | cons p ps ih =>
      rw [List.foldl_cons, ih, pathBytes_fold]
      simp only [Prefix.toOpening, records, record, ByteArray.append_assoc]
  simpa [encodeOpenings] using fold ByteArray.empty

theorem log_query {α : Type} (log : Log) (q : ByteArray) (thenDo : Digest → OProg α) :
    (OProg.query q thenDo).runLog log = (logDigest log q).bind fun d => (thenDo d).runLog log := by
  rw [OProg.runLog, logDigest]
  cases log.find? (fun e => decide (e.1 = q)) <;> rfl

theorem climb_replayLog (log : Log) (raw : Proof) (p h off : Nat) (ss : List Digest)
    (start top : Digest) (k : Digest → Nat → OProg Bool)
    (fits : off + (pathBytes ss).size ≤ raw.size)
    (bytes : raw.extract off (off + (pathBytes ss).size) = pathBytes ss)
    (valid : walkLog log p ss h start = some top)
    (hk : (k top (off + (pathBytes ss).size)).runLog log = some true) :
    (climbN raw ss.length start (p / 2 ^ h) off k).runLog log = some true := by
  induction ss generalizing h off start with
  | nil =>
    change some start = some top at valid
    cases valid
    simpa only [List.length_nil, climbN, pathBytes, ByteArray.size_empty, Nat.add_zero] using hk
  | cons sib ss ih =>
    have dsize : (digestBytes sib).size = 32 := by simp [digestBytes, ByteArray.size]
    have spl : off + 32 + (pathBytes ss).size ≤ raw.size := by
      simpa only [pathBytes, ByteArray.size_append, dsize, Nat.add_assoc] using fits
    obtain ⟨left, right⟩ := Slices.exact_substrings
      (raw := raw) (a := digestBytes sib) (b := pathBytes ss) (off := off)
      (by simpa only [dsize] using spl) (by simpa only [pathBytes] using bytes)
    simp only [dsize] at left right
    change (logDigest log (branchInput (p.testBit h) start sib)).bind _ = _ at valid
    obtain ⟨mid, hm, hvalid⟩ := Option.bind_eq_some_iff.mp valid
    have query :
        (if (p / 2 ^ h) % 2 = 0 then digestBytes (Multiproof.TruncatedMerkle.trimDigest start) ++ raw.extract off (off + 32)
          else raw.extract off (off + 32) ++ digestBytes (Multiproof.TruncatedMerkle.trimDigest start)) = branchInput (p.testBit h) start sib := by
      rw [left, branchInput, Nat.testBit_eq_decide_div_mod_eq]
      have append_eq (a b : Digest) :
          digestBytes a ++ digestBytes b = Lvm.FS.toQ (a.toList ++ b.toList) := by
        apply ByteArray.ext
        simp [digestBytes, Lvm.FS.toQ, ByteArray.data_append, Vector.toList]
      by_cases zero : (p / 2 ^ h) % 2 = 0
      · simp [zero,Lvm.FS.pathQuery,append_eq]
      · have one : (p / 2 ^ h) % 2 = 1 := by omega
        simp [one,Lvm.FS.pathQuery,append_eq]
    rw [List.length_cons, climbN, if_neg (by omega : ¬ raw.size < off + 32), log_query, query, hm]
    simp only [Option.bind]
    have division : p / 2 ^ h / 2 = p / 2 ^ (h + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [division]
    exact ih _ _ mid spl right hvalid (by
      simpa only [pathBytes, ByteArray.size_append, dsize, Nat.add_assoc] using hk)

def ValidOpening (log : Log) (raw : Proof) (co ht lv lb : Nat) (p : Prefix) : Prop :=
  p.row.size = lb ∧ p.position < 2 ^ ht ∧ p.Good log (ht - lv) ∧
    Lvm6.V.capHit raw co ht lv p.position p.current = true

theorem record_length {log : Log} {raw : Proof} {co ht lv lb : Nat} {p : Prefix}
    (valid : ValidOpening log raw co ht lv lb p) :
    (record p).size = lb + 32 * (ht - lv) := by
  rw [record, ByteArray.size_append, pathBytes_size, valid.1, List.length_reverse, valid.2.2.1.1]

theorem records_length (log : Log) (raw : Proof) (co ht lv lb : Nat) (opened : List Prefix)
    (valid : ∀ p ∈ opened, ValidOpening log raw co ht lv lb p) :
    (records opened).size = opened.length * (lb + 32 * (ht - lv)) := by
  induction opened with
  | nil => simp [records]
  | cons p tail ih =>
    rw [records, ByteArray.size_append, record_length (valid p (by simp)),
      ih (fun r hr => valid r (by simp [hr])), List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

theorem open_replayLog (log : Log) (raw : Proof) (co ht lv lb : Nat)
    (opened : List Prefix) (off : Nat) (k : Nat → List Nat → OProg Bool)
    (valid : ∀ p ∈ opened, ValidOpening log raw co ht lv lb p)
    (fits : off + (records opened).size ≤ raw.size)
    (bytes : raw.extract off (off + (records opened).size) = records opened)
    (hk : (k (off + (records opened).size)
      (Slices.offsets off (lb + 32 * (ht - lv)) opened.length)).runLog log = some true) :
    (openN raw co ht lv lb (opened.map Prefix.position) off k).runLog log = some true := by
  induction opened generalizing off k with
  | nil =>
    simpa only [List.map_nil, List.length_nil, records, ByteArray.size_empty, Nat.add_zero,
      Slices.offsets, List.range_zero, openN] using hk
  | cons p tail ih =>
    have hv := valid p (by simp)
    have ht' : ∀ q ∈ tail, ValidOpening log raw co ht lv lb q := fun q hq => valid q (by simp [hq])
    have hp := record_length hv
    have fitsSplit : off + (record p).size + (records tail).size ≤ raw.size := by
      simpa only [records, ByteArray.size_append, Nat.add_assoc] using fits
    obtain ⟨one, rest⟩ := Slices.exact_substrings
      (raw := raw) (a := record p) (b := records tail) (off := off) fitsSplit
      (by simpa only [records] using bytes)
    have pathFits : off + p.row.size + (pathBytes p.siblingsRev.reverse).size ≤ raw.size := by
      simp only [record, ByteArray.size_append] at fitsSplit
      omega
    obtain ⟨row, paths⟩ := Slices.exact_substrings pathFits (by simpa only [record] using one)
    rw [hv.1] at row paths
    have split : off + lb + (pathBytes p.siblingsRev.reverse).size = off + (record p).size := by
      rw [record, ByteArray.size_append, hv.1, Nat.add_assoc]
    have good := hv.2.2.1.2
    change (logDigest log p.row).bind (walkLog log p.position p.siblingsRev.reverse 0) = _ at good
    obtain ⟨start, hstart, hwalk⟩ := Option.bind_eq_some_iff.mp good
    rw [List.map_cons, openN, if_neg (by omega), log_query, row, hstart]
    simp only [Option.bind]
    rw [Nat.mod_eq_of_lt hv.2.1]
    have run := climb_replayLog log raw p.position 0 (off+lb) p.siblingsRev.reverse start p.current
      (fun top next => if Lvm6.V.capHit raw co ht lv p.position top then
        openN raw co ht lv lb (tail.map Prefix.position) next (fun last os => k last (off :: os))
        else .ret false)
      (by simpa only [hv.1] using pathFits) paths hwalk ?_
    · simpa [hv.2.2.1.1] using run
    · rw [split, if_pos hv.2.2.2]
      apply ih _ _ ht' fitsSplit rest
      rw [List.length_cons, Slices.offsets_cons, records, ByteArray.size_append, hp, ← Nat.add_assoc] at hk
      simpa only [hp] using hk

end Multiproof.SmallCaps
