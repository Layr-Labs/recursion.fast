import WideVerifier
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000
namespace Lvm6.CompactB.B26
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Wide
abbrev wideRawBytes : Nat := 84392
def FrontMatches (front raw : ByteArray) : Prop :=
  front.size = frontBytes ∧ raw.size = wideRawBytes ∧
    ∀ r ∈ regionswide, raw.extract r.1 r.2.1 = front.extract r.2.2 (r.2.2 + (r.2.1 - r.1))

/-- `raw` agrees with `ops` on all 3 opening frameswide. -/
def FramesMatch (ops : Array ByteArray) (raw : ByteArray) : Prop :=
  ops.toList.map ByteArray.size = frameSizeswide ∧
    ∀ i < 3, ∀ f, frameswide[i]? = some f → raw.extract f.1 (f.1 + f.2) = ops[i]!

theorem weave_matches (front : ByteArray) (ops : Array ByteArray)
    (hf : front.size = frontBytes) (ho : ops.toList.map ByteArray.size = frameSizeswide) :
    FrontMatches front (weave front ops) ∧ FramesMatch ops (weave front ops) := by
  have hlen : ops.size = 3 := by
    have := congrArg List.length ho
    simpa [frameSizeswide] using this
  have hsz : ∀ i (hi : i < 3), (ops.getD i ByteArray.empty).size = frameSizeswide.getD i 0 := fun i hi => by
    have hi' := congrArg (fun l => l[i]?) ho
    have he : ops[i]? = some (ops.getD i ByteArray.empty) := by
      simp [Array.getD, hi, hlen]
    rw [List.getElem?_map, Array.getElem?_toList, he] at hi'
    have hf' : frameSizeswide[i]? = some (frameSizeswide.getD i 0) := by
      interval_cases i <;> rfl
    rw [hf'] at hi'
    simpa using hi'
  set f0 := front.extract 0 11224
  set f1 := front.extract 11224 11656
  set f2 := front.extract 11656 16200
  set f3 := front.extract 16200 16520
  set o0 := ops.getD 0 ByteArray.empty
  set o1 := ops.getD 1 ByteArray.empty
  set o2 := ops.getD 2 ByteArray.empty
  have sf0 : f0.size = 11224 := by simp [f0, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf1 : f1.size = 432 := by simp [f1, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf2 : f2.size = 4544 := by simp [f2, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have sf3 : f3.size = 320 := by simp [f3, ByteArray.size_extract, hf, frontBytes, logicalFrontB]
  have so0 : o0.size = 28800 := hsz 0 (by decide)
  have so1 : o1.size = 20832 := hsz 1 (by decide)
  have so2 : o2.size = 18240 := hsz 2 (by decide)
  have hw : weave front ops = f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 := rfl
  have hwsz : (weave front ops).size = wideRawBytes := by
    rw [hw]
    simp only [ByteArray.size_append, sf0, sf1, sf2, sf3, so0, so1, so2]
  have hget : ∀ i < 3, ops[i]! = ops.getD i ByteArray.empty := fun i hi => by
    have hi' : i < ops.size := by omega
    simp [Array.getD, hi']
  refine ⟨⟨hf, hwsz, fun r hr => ?_⟩, ⟨ho, fun i hi f hf' => ?_⟩⟩
  · simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · have ha : weave front ops = f0 ++ (o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      conv_lhs => rw [ha, show (11224 : Nat) = f0.size from sf0.symm, ByteArray.extract_prefix]
      rfl
    · have ha : weave front ops = (f0 ++ o0) ++ f1 ++ (o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0).size = 40024 := by simp only [ByteArray.size_append, sf0, so0]
      have hm : (f0 ++ o0).size + f1.size = 40456 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1) ++ f2 ++ (o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1).size = 61288 := by simp only [ByteArray.size_append, sf0, so0, sf1, so1]
      have hm : (f0 ++ o0 ++ f1 ++ o1).size + f2.size = 65832 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size = 84072 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2]
      have hm : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size + f3.size = 84392 := by omega
      conv_lhs => rw [hw, ← hp, ← hm, ByteArray.extract_suffix]
      rfl
  · rw [hget i hi]
    interval_cases i
    · simp [frameswide] at hf'; subst hf'
      have ha : weave front ops = f0 ++ o0 ++ (f1 ++ o1 ++ f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      rw [ha, show (11224 : Nat) = f0.size from sf0.symm, show (28800 : Nat) = o0.size from so0.symm,
          ByteArray.extract_mid]
    · simp [frameswide] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1) ++ o1 ++ (f2 ++ o2 ++ f3) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1).size = 40456 := by simp only [ByteArray.size_append, sf0, so0, sf1]
      rw [ha, ← hp, show (20832 : Nat) = o1.size from so1.symm, ByteArray.extract_mid]
    · simp [frameswide] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1 ++ f2) ++ o2 ++ f3 := hw
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2).size = 65832 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2]
      rw [ha, ← hp, show (18240 : Nat) = o2.size from so2.symm, ByteArray.extract_mid]

theorem readField_eq_raw {front raw : ByteArray} (hM : FrontMatches front raw) {off size : Nat} {bs : ByteArray}
    (hr : readFieldwide front off size = some bs) :
    off + size ≤ raw.size ∧ raw.extract off (off + size) = bs := by
  unfold readFieldwide at hr
  cases hfind : regionswide.find? (fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop)) with
  | none => rw [hfind] at hr; cases hr
  | some reg =>
    obtain ⟨start, stop, dest⟩ := reg
    rw [hfind] at hr
    dsimp only at hr
    split at hr
    · rename_i hpos
      cases hr
      have hmem : (start, stop, dest) ∈ regionswide := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have hstop : stop ≤ wideRawBytes := by
        simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have heq := hM.2.2 (start, stop, dest) hmem
      have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
        have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
        simpa [Nat.add_sub_of_le hpred.1] using this
      have hdest : dest + (stop - start) ≤ frontBytes := by
        simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h <;> cases h <;> decide
      have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
          front.extract (dest + (off - start)) (dest + (off - start) + size) := by
        have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
          (by omega) (by rw [hM.1]; exact hdest)
        simpa [Nat.add_assoc] using this
      exact ⟨by rw [hM.2.1]; omega, by rw [← hex1, heq, hex2]⟩
    · cases hr

theorem digestAt_eq_of_extract {b : ByteArray} {off : Nat} {d : Digest}
    (hsz : off + 32 ≤ b.size) (heq : b.extract off (off + 32) = Lvm.digestBytes d) :
    Lvm.digestAt b off = d := by
  apply Vector.ext
  intro i hi
  have h1 : (b.extract off (off + 32)).data.toList[i]! = (Lvm.digestBytes d).data.toList[i]! := by
    rw [heq]
  have h2 : (b.extract off (off + 32)).data.toList[i]! = b.get! (off + i) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!]
    rw [getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_drop,
        getElem!_pos b.data (off + i) (by rw [ByteArray.size] at hsz; omega)]
    rfl
  have h3 : (Lvm.digestBytes d).data.toList[i]! = d[i] := by
    show d.toArray.toList[i]! = d[i]
    rw [getElem!_pos d.toArray.toList i (by simp [d.size_toArray]; omega)]
    rfl
  rw [Lvm.digestAt, Vector.getElem_ofFn, ← h2, h1, h3]

theorem capHit_of_capHitFront {front raw : ByteArray} (hM : FrontMatches front raw)
    {co ht lv p : Nat} {top : Digest} (hc : capHitFrontwide front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHitFrontwide at hc
  dsimp only at hc
  split at hc
  · rename_i hlt
    cases hr : readFieldwide front (co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))) 32 with
    | none => simp [hr] at hc
    | some bs =>
      rw [hr] at hc
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hsz, hex⟩ := readField_eq_raw hM hr
      rw [hc] at hex
      have hd := digestAt_eq_of_extract hsz hex
      unfold Lvm6.V.capHit
      simp [hlt, hd]
  · cases hc

theorem foldl_append_size (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).size = acc.size + 32 * ds.length := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, digestBytes_size', List.length_cons]
    omega

theorem foldl_append_prefix (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract 0 acc.size = acc := by
  induction ds generalizing acc with
  | nil => exact ByteArray.extract_self acc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have h1 := ih (acc ++ Lvm.digestBytes d)
    have hsz : acc.size ≤ (acc ++ Lvm.digestBytes d).size := by simp [ByteArray.size_append]
    have h2 : ((ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract 0 acc.size =
        (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 acc.size := by
      have := ByteArray.extract_extract (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d))
        0 0 (acc ++ Lvm.digestBytes d).size acc.size (by omega)
        (by rw [foldl_append_size]; omega)
      simpa using this
    rw [← h2, h1, ByteArray.extract_append_left_exact _ _ _ _ (le_refl _), ByteArray.extract_self]

theorem foldl_append_at (acc : ByteArray) (ds : List Digest) :
    ∀ j < ds.length,
      (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract (acc.size + 32 * j) (acc.size + 32 * j + 32) =
        Lvm.digestBytes (ds.getD j Lvm.zeroDigest) := by
  induction ds generalizing acc with
  | nil => intro j hj; cases hj
  | cons d ds ih =>
    intro j hj
    simp only [List.foldl_cons]
    cases j with
    | zero =>
      have h1 := foldl_append_prefix (acc ++ Lvm.digestBytes d) ds
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      have h2 : ((ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract acc.size (acc.size + 32) =
          (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract acc.size (acc.size + 32) := by
        have := ByteArray.extract_extract (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d))
          0 acc.size (acc ++ Lvm.digestBytes d).size 32 (by omega) (by rw [foldl_append_size]; omega)
        simpa using this
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [← h2, h1, ByteArray.extract_append_right_exact _ _ _ _ (le_refl _),
          Nat.sub_self, Nat.add_sub_cancel_left, ← digestBytes_size' d, ByteArray.extract_self]
      rfl
    | succ j =>
      have h1 := ih (acc ++ Lvm.digestBytes d) j (Nat.lt_of_succ_lt_succ hj)
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      rw [hsz] at h1
      have ha : acc.size + 32 + 32 * j = acc.size + 32 * (j + 1) := by omega
      rw [ha] at h1
      simpa using h1

theorem encodeOpening_size (p : Prefix) :
    (encodeOpening p).size = p.row.size + 32 * p.siblingsRev.length := by
  unfold encodeOpening
  rw [foldl_append_size, List.length_reverse]

theorem ByteArray.append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem ByteArray.append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem foldl_openings_append (acc : ByteArray) (ps : List Prefix) :
    ps.foldl (fun a q => a ++ encodeOpening q) acc =
      acc ++ encodeOpenings ps := by
  unfold encodeOpenings
  induction ps generalizing acc with
  | nil => exact (ByteArray.append_empty_right acc).symm
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ encodeOpening p), ih (ByteArray.empty ++ encodeOpening p),
        ByteArray.append_empty_left, ByteArray.append_assoc']

theorem openNT_of_prefixes (L : Log) (front raw : ByteArray) (hM : FrontMatches front raw)
    (co ht lv lb : Nat) :
    ∀ (ps : List Prefix) (off : Nat) (k : Nat → List Nat → OProg Bool),
      (∀ o ∈ ps, PrefixOk L lb (ht - lv) o ∧ o.position < 2 ^ ht ∧ capHitFrontwide front co ht lv o.position o.current = true) →
      off + (encodeOpenings ps).size ≤ raw.size →
      raw.extract off (off + (encodeOpenings ps).size) = encodeOpenings ps →
      (openNT raw co ht lv lb (ps.map Prefix.position) off k).runLog L =
        (k (off + ps.length * (lb + 32 * (ht - lv)))
          ((List.range ps.length).map fun idx => off + idx * (lb + 32 * (ht - lv)))).runLog L
  | [], off, k, _, _, _ => by
    simp [openNT]
  | o :: os, off, k, hall, hsz, hex => by
    have ho := hall o (by simp)
    obtain ⟨⟨hrsz, hslen, e₀, he₀, hcl⟩, hlt, hcap⟩ := ho
    have hrec : (encodeOpening o).size = lb + 32 * (ht - lv) := by
      rw [encodeOpening_size, hrsz, hslen]
    have hcons : encodeOpenings (o :: os) = encodeOpening o ++ encodeOpenings os := by
      unfold encodeOpenings
      simp only [List.foldl_cons]
      rw [ByteArray.append_empty_left, foldl_openings_append]
      rfl
    rw [hcons, ByteArray.size_append, hrec] at hsz hex
    have hexO : raw.extract off (off + (lb + 32 * (ht - lv))) = encodeOpening o := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size))
        (lb + 32 * (ht - lv)) (by omega) hsz
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hex, ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← hrec, ByteArray.extract_self]
    have hexRest : raw.extract (off + (lb + 32 * (ht - lv)))
        (off + (lb + 32 * (ht - lv)) + (encodeOpenings os).size) = encodeOpenings os := by
      have h1 := ByteArray.extract_extract raw off (lb + 32 * (ht - lv))
        (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size)) (encodeOpenings os).size (by omega) hsz
      rw [← h1, hex, ByteArray.extract_append_right_exact _ _ _ _ (by omega)]
      have h2 : lb + 32 * (ht - lv) + (encodeOpenings os).size - (encodeOpening o).size = (encodeOpenings os).size := by omega
      have h3 : lb + 32 * (ht - lv) - (encodeOpening o).size = 0 := by omega
      rw [h2, h3, ByteArray.extract_self]
    have hexRow : raw.extract off (off + lb) = o.row := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv))) lb (by omega) (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hexO, encodeOpening, ← hrsz, foldl_append_prefix]
    have hexSib : ∀ j < ht - lv,
        raw.extract (off + lb + 32 * j) (off + lb + 32 * j + 32) =
          Lvm.digestBytes (o.siblingsRev.reverse.getD j Lvm.zeroDigest) := by
      intro j hj
      have h1 := ByteArray.extract_extract raw off (lb + 32 * j) (off + (lb + 32 * (ht - lv))) 32
        (by omega) (by omega)
      have ha : off + (lb + 32 * j) = off + lb + 32 * j := by omega
      rw [ha] at h1
      rw [← h1, hexO, encodeOpening]
      have h2 := foldl_append_at o.row o.siblingsRev.reverse j (by rw [List.length_reverse]; omega)
      simpa [hrsz, Nat.add_assoc] using h2
    simp only [List.map_cons, openNT]
    rw [ite_eq_right (by omega), hexRow]
    simp only [OProg.runLog, he₀, Option.bind_some]
    have hmod : o.position % 2 ^ ht = o.position := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hclRun := climbNT_of_ClimbLog L raw (ht - lv) 0 o.position e₀.2 o.current o.siblingsRev.reverse (off + lb)
      (fun top off' => if Lvm6.V.capHit raw co ht lv o.position top then
        openNT raw co ht lv lb (os.map Prefix.position) off' fun off'' oss => k off'' (off :: oss)
        else .ret false)
      hcl (by omega) hexSib
    simp only [Nat.pow_zero, Nat.div_one] at hclRun
    rw [hclRun, ite_eq_left (capHit_of_capHitFront hM hcap)]
    have hoff : off + lb + 32 * (ht - lv) = off + (lb + 32 * (ht - lv)) := by omega
    rw [hoff]
    have ih := openNT_of_prefixes L front raw hM co ht lv lb os (off + (lb + 32 * (ht - lv)))
      (fun off'' oss => k off'' (off :: oss)) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by omega) hexRest
    rw [ih]
    have hlen : off + (lb + 32 * (ht - lv)) + os.length * (lb + 32 * (ht - lv)) =
        off + (os.length + 1) * (lb + 32 * (ht - lv)) := by ring
    have hrange : off :: ((List.range os.length).map fun idx => off + (lb + 32 * (ht - lv)) + idx * (lb + 32 * (ht - lv))) =
        (List.range (os.length + 1)).map fun idx => off + idx * (lb + 32 * (ht - lv)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    rw [hlen, hrange]; rfl

/-- `ops` is a prefix of `opsAll`. -/
def IsPrefixArr (ops opsAll : Array ByteArray) : Prop :=
  ops.size ≤ opsAll.size ∧ ∀ i < ops.size, ops[i]! = opsAll[i]!

theorem IsPrefixArr.push_eq {ops opsAll : Array ByteArray} {x : ByteArray}
    (hp : IsPrefixArr (ops.push x) opsAll) :
    IsPrefixArr ops opsAll ∧ ops.size < opsAll.size ∧ opsAll[ops.size]! = x := by
  have hlt : ops.size < opsAll.size := by
    have := hp.1; simp [Array.size_push] at this; omega
  have heq : opsAll[ops.size]! = x := by
    have h1 := hp.2 ops.size (by simp [Array.size_push])
    have h2 : (ops.push x)[ops.size]! = x := by
      rw [getElem!_pos (ops.push x) ops.size (by simp [Array.size_push]), Array.getElem_push_eq]
    rw [h2] at h1; exact h1.symm
  refine ⟨⟨by omega, fun i hi => ?_⟩, hlt, heq⟩
  have h1 := hp.2 i (by simp [Array.size_push]; omega)
  have h2 : (ops.push x)[i]! = ops[i]! := by
    rw [getElem!_pos (ops.push x) i (by simp [Array.size_push]; omega),
        getElem!_pos ops i hi, Array.getElem_push_lt hi]
  rw [← h2]; exact h1

/-- Continuation invariant: whenever the compact continuation accepts some `(raw, opsAll, acc)`,
it satisfies `FrontMatches`, `FramesMatch`, `IsPrefixArr`, and the unpacked continuation accepts on `raw`. -/
def ContSim (L : Log) (front : ByteArray) (kc : Driver → OProg (Option Decoded))
    (kn : ByteArray → NS → OProg Bool) : Prop :=
  ∀ s raw opsAll acc,
    (kc s).runLog L = some (some (raw, opsAll, acc)) →
    FrontMatches front raw ∧ FramesMatch opsAll raw ∧ IsPrefixArr s.openings opsAll ∧
      (kn raw s.cursor).runLog L = some true

private theorem sim_rep (L : Log) (front : ByteArray) (P : Prims StepC) (Q : ByteArray → Prims NStep)
    (hseqP : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskipP : P.skip = fun s k => k s)
    (hseqQ : ∀ raw, (Q raw).seq = fun a b ns k => a ns fun ns' => b ns' k)
    (hskipQ : ∀ raw, (Q raw).skip = fun ns k => k ns)
    (fc : StepC) (fn : ByteArray → NStep)
    (hstep : ∀ kc kn, ContSim L front kc kn → ContSim L front (fun s => fc s kc) (fun raw ns => fn raw ns (kn raw))) :
    ∀ m kc kn, ContSim L front kc kn →
      ContSim L front (fun s => P.rep fc m s kc) (fun raw ns => (Q raw).rep (fn raw) m ns (kn raw))
  | 0, kc, kn, h => by simpa [Prims.rep, hskipP, hskipQ] using h
  | m + 1, kc, kn, h => by
    simp only [Prims.rep, hseqP, hseqQ]
    exact hstep _ _ (sim_rep L front P Q hseqP hskipP hseqQ hskipQ fc fn hstep m kc kn h)

private theorem sim_rd (L : Log) (front : ByteArray) (levs : List Lev) (w : Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsCwide front levs).rd w s kc)
      (fun raw ns => (PNT raw levs).rd w ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsCwide] at hrun
  cases hr : readFieldwide front s.cursor.off w with
  | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
  | some bs =>
    rw [hr] at hrun
    obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
    obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
    refine ⟨hFM, hFr, hPref, ?_⟩
    simp only [PNT, PN]
    rw [ite_eq_right (by omega), hex]
    exact hkn

private theorem sim_draw (L : Log) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsCwide front levs).draw chk upd s kc)
      (fun raw ns => (PNT raw levs).draw chk upd ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsCwide] at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog, Option.bind_eq_some_iff] at hrun
    obtain ⟨e, he, hrest⟩ := hrun
    split at hrest
    · rename_i hchk
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrest
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [PNT, PN, ite_eq_left hcap, OProg.runLog, he, Option.bind_some]
      rw [ite_eq_left hchk]
      exact hkn
    · simp [OProg.runLog] at hrest
  · simp [OProg.runLog] at hrun

private theorem sim_posRest (L : Log) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ cs kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsCwide front levs).posRest ht cs s kc)
        (fun raw ns => (PNT raw levs).posRest ht cs ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.posRest, primsCwide, PNT, PN] using h
  | c :: cs, kc, kn, h => by
    simp only [Prims.posRest, primsCwide, PNT, PN]
    exact sim_draw L front levs tt (addPs ht c) _ _ (sim_posRest L front levs ht cs kc kn h)

private theorem sim_item (L : Log) (front : ByteArray) (levs : List Lev) (it : Lvm6.V.Item)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsCwide front levs).item levs it s kc)
      (fun raw ns => (PNT raw levs).item levs it ns (kn raw)) := by
  cases it with
  | E n =>
    exact sim_rep L front (primsCwide front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsCwide front levs).rd 16) (fun raw => (PNT raw levs).rd 16)
      (sim_rd L front levs 16) n kc kn hk
  | K n =>
    exact sim_rep L front (primsCwide front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsCwide front levs).rd 8) (fun raw => (PNT raw levs).rd 8)
      (sim_rd L front levs 8) n kc kn hk
  | cap i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsCwide] at hrun
    cases hr : readFieldwide front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
    | some bs =>
      rw [hr] at hrun
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
      obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [Prims.item, PNT, PN]
      rw [ite_eq_right (by omega), hex]
      exact hkn
  | B => exact sim_draw L front levs tt keepPs kc kn hk
  | G g => exact sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) keepPs kc kn hk)
  | D n =>
    exact sim_rep L front (primsCwide front levs) (fun raw => PNT raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsCwide front levs).draw tt keepPs) (fun raw => (PNT raw levs).draw tt keepPs)
      (sim_draw L front levs tt keepPs) n kc kn hk
  | pos i g =>
    simp only [Prims.item, primsCwide, PNT, PN]
    intro s raw opsAll acc hrun
    exact (sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) _ _ _ (sim_posRest L front levs _ _ kc kn hk)))
      { s with cursor := { s.cursor with ps := [] } } raw opsAll acc hrun
  | «open» i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsCwide] at hrun
    cases hc : s.cursor.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frameswide[i]? with
      | none => rw [hc, hf] at hrun; simp [OProg.runLog] at hrun
      | some f =>
        rw [hc, hf] at hrun
        dsimp only at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hcond
          have hiEq : s.openings.size = i := by omega
          have hoffEq : s.cursor.off = f.1 := by omega
          rw [OProg.runLog_bind] at hrun
          obtain ⟨res, hopen, hcont⟩ := Option.bind_eq_some_iff.mp hrun
          cases res with
          | none => simp [OProg.runLog] at hcont
          | some pair =>
            obtain ⟨opened, next⟩ := pair
            dsimp only at hcont
            split at hcont
            · rename_i hallB
              rw [encodeOpeningsFast_eq] at hcont
              split at hcont
              · simp [OProg.runLog] at hcont
              · rename_i hszCond
                have hOutF : (encodeOpenings opened).size = f.2 := by omega
                have hOutRec : (encodeOpenings opened).size =
                    s.cursor.ps.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) := by omega
                obtain ⟨hFM, hFr, hPrefPush, hkn⟩ := hk _ raw opsAll acc hcont
                obtain ⟨hPref, hltAll, hOpsEq⟩ := IsPrefixArr.push_eq hPrefPush
                obtain ⟨hposEq, hOk⟩ := openCompressed_runLog_ok L (ht - capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) 0
                  (rowRecoveryOf front s.read.input s.cursor.acc i).bytes (rowRecoveryOf front s.read.input s.cursor.acc i).fill
                  s.cursor.ps s.read opened next hopen
                have hlt3 : i < 3 := by
                  have : opsAll.size = 3 := by
                    have := congrArg List.length hFr.1
                    simpa [frameSizeswide] using this
                  omega
                have hFrameRaw : raw.extract f.1 (f.1 + f.2) = encodeOpenings opened := by
                  rw [hFr.2 i hlt3 f hf, ← hiEq, hOpsEq]
                have hfBound : f.1 + f.2 ≤ raw.size := by
                  rw [hFM.2.1]
                  have : i < 3 := hlt3
                  interval_cases i <;> simp [frameswide] at hf <;> subst hf <;> decide
                have hall : ∀ o ∈ opened,
                    PrefixOk L (8 * min (occL levs ht wd) wd) (ht - capOfL levs ht wd) o ∧
                    o.position < 2 ^ ht ∧
                    capHitFrontwide front co ht (capOfL levs ht wd) o.position o.current = true := by
                  intro o ho
                  have h1 := List.all_eq_true.mp hallB o ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact ⟨hOk o ho, h1.1.2, h1.2⟩
                refine ⟨hFM, hFr, hPref, ?_⟩
                simp only [Prims.item, PNT, hc]
                have hopenRun := openNT_of_prefixes L front raw hFM co ht (capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) opened f.1
                  (fun off' os => kn raw { s.cursor with
                    off := off'
                    acc := .rows i s.cursor.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd) os :: s.cursor.acc })
                  hall (by rw [hOutF]; exact hfBound) (by rw [hOutF]; exact hFrameRaw)
                rw [hposEq, ← hoffEq] at hopenRun
                rw [hopenRun]
                have hlenEq : opened.length = s.cursor.ps.length := by
                  have := congrArg List.length hposEq; simpa using this
                rw [hlenEq, ← hOutRec]
                exact hkn
            · simp [OProg.runLog] at hcont

theorem sim_walk (L : Log) (front : ByteArray) (levs : List Lev) :
    ∀ sched kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsCwide front levs).walk levs sched s kc)
        (fun raw ns => (PNT raw levs).walk levs sched ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.walk, primsCwide, PNT, PN] using h
  | it :: rest, kc, kn, h => by
    simp only [Prims.walk, primsCwide, PNT, PN]
    exact sim_item L front levs it _ _ (sim_walk L front levs rest kc kn h)

/-- Helper: replay `verifyCompactWithwide` for an abstract decision function `F` (avoids unfolding `FBcB`). -/
theorem verifyCompactWith_replays (L : Log) (F : ByteArray → List NV → Bool) (vk c : Digest) (front payload : Proof)
    (dec : Decoded)
    (hfrontB1 : front.extract 8 16 = putLE64 1)
    (hver : (verifyCompactWithwide (toVB P17Bwide) F vk c front payload).runLog L =
      some (some dec)) :
    let raw := dec.1
    isS raw = true ∧ Cert.isB raw = true ∧ raw.size = wideRawBytes ∧
      FrontMatches front raw ∧
      (Lvm.u64At raw 8 == 1) = true ∧
      (VS6MT Cert.magicB (toVB P17Bwide) F vk c raw).runLog L = some true := by
  obtain ⟨raw, opsAll, acc⟩ := dec
  unfold verifyCompactWithwide at hver
  split at hver
  · rename_i hfront
    dsimp only at hver
    split at hver
    · rename_i hhdr
      simp only [OProg.runLog, Option.bind_eq_some_iff] at hver
      obtain ⟨e₀, he₀, e₁, he₁, hwalk⟩ := hver
      have hfin : ContSim L front (finishCwide front F)
          (fun raw' ns => .ret (F raw' ns.acc && decide (raw'.size ≤ ns.off))) := by
        intro s raw' ops' acc' hrun
        unfold finishCwide at hrun
        rw [weaveFast_eq] at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hokF
          dsimp only at hrun
          simp only [OProg.runLog, Option.some.injEq] at hrun
          split at hrun
          · rename_i hFB
            have hEq : (weave front s.openings, s.openings, s.cursor.acc) = (raw', ops', acc') :=
              Option.some.inj hrun
            have hrw : raw' = weave front s.openings := (congrArg Prod.fst hEq).symm
            have hops : ops' = s.openings := (congrArg (fun x => x.2.1) hEq).symm
            have haccEq : acc' = s.cursor.acc := (congrArg (fun x => x.2.2) hEq).symm
            subst hops
            have hsizes : s.openings.toList.map ByteArray.size = frameSizeswide := by
              by_contra hne; exact hokF (Or.inl hne)
            have hoff : s.cursor.off = wideRawBytes := by
              by_contra hne; exact hokF (Or.inr (Or.inl hne))
            obtain ⟨hFM, hFr⟩ := weave_matches front s.openings hfront.1 hsizes
            rw [hrw]
            refine ⟨hFM, hFr, ⟨le_refl _, fun _ _ => rfl⟩, ?_⟩
            simp [OProg.runLog, hFB, hFM.2.1, hoff]
          · cases hrun
      obtain ⟨hFM, -, -, hdrive⟩ := sim_walk L front (toVB P17Bwide).levs (toVB P17Bwide).sched _ _ hfin
        _ raw opsAll acc hwalk
      have hreg0 : raw.extract 0 11224 = front.extract 0 11224 :=
        hFM.2.2 (0, 11224, 0) (by simp [regionswide])
      have hhl : V.hdrLen (toVB P17Bwide) = 824 := rfl
      have hhdrRaw : raw.extract 0 (V.hdrLen (toVB P17Bwide)) = front.extract 0 (V.hdrLen (toVB P17Bwide)) := by
        have h1 := ByteArray.extract_extract raw 0 0 11224 824 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 0 11224 824 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1 h2
        rw [hhl, ← h1, hreg0, h2]
      have hrawB1 : raw.extract 8 16 = putLE64 1 := by
        have h1 := ByteArray.extract_extract raw 0 8 11224 8 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 8 11224 8 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.zero_add] at h1 h2
        rw [← h1, hreg0, h2, hfrontB1]
      have hbyteB1 : ∀ k < 8, raw.get! (8 + k) = (putLE64 1).get! k := fun k hk => by
        have h1 : (raw.extract 8 16).data.toList[k]! = (putLE64 1).data.toList[k]! := by rw [hrawB1]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!] at h1 ⊢
        have hrSz : raw.data.size = 84392 := hFM.2.1
        rw [getElem!_pos _ k (by simp [hrSz]; omega), List.getElem_take, List.getElem_drop,
            getElem!_pos (putLE64 1).data.toList k (by simp [putLE64]; omega)] at h1
        rw [getElem!_pos raw.data (8 + k) (by omega), getElem!_pos (putLE64 1).data k (by simp [putLE64]; omega)]
        simpa using h1
      have hb1Raw : (Lvm.u64At raw 8 == 1) = true := by
        unfold Lvm.u64At
        dsimp only
        rw [hbyteB1 0 (by decide), hbyteB1 1 (by decide), hbyteB1 2 (by decide), hbyteB1 3 (by decide),
            hbyteB1 4 (by decide), hbyteB1 5 (by decide), hbyteB1 6 (by decide), hbyteB1 7 (by decide)]
        decide
      have h7raw : raw.data.getD 7 0 = 0x03 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17Bwide).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h7 := List.all_eq_true.mp hokRaw.1.1.1.1.1 7 (by decide)
        simp only [beq_iff_eq] at h7
        have hg := V.get7_extract raw 824 (by decide) (by rw [hFM.2.1]; decide)
        rw [hg] at h7
        simpa [Cert.magicB] using h7
      have h0raw : raw.data.getD 0 0 = 0x53 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17Bwide).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h0 := List.all_eq_true.mp hokRaw.1.1.1.1.1 0 (by decide)
        simp only [beq_iff_eq] at h0
        have hg0 : (raw.extract 0 824).get! 0 = raw.data.getD 0 0 := by
          have hszR : raw.data.size = 84392 := hFM.2.1
          show (raw.extract 0 824).data[0]! = raw.data.getD 0 0
          rw [ByteArray.data_extract, getElem!_pos _ 0 (by simp [hszR]), Array.getElem_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
          rfl
        rw [hg0] at h0
        simpa [Cert.magicB] using h0
      have hSraw : isS raw = true := by unfold isS; rw [h0raw]; decide
      have hBraw : Cert.isB raw = true := by unfold Cert.isB; rw [h7raw]; decide
      refine ⟨hSraw, hBraw, hFM.2.1, hFM, hb1Raw, ?_⟩
      unfold VS6MT
      rw [ite_eq_left (by rw [hFM.2.1, hhl]; decide), hhdrRaw, ite_eq_left hhdr]
      simp only [OProg.runLog, he₀, Option.bind_some, he₁]
      exact hdrive
    · simp [OProg.runLog] at hver
  · simp [OProg.runLog] at hver

end Lvm6.CompactB.B26
