import Lvm6QLinkBridge
import ProjectedTapeWords

section
-- ProjectedLaneBridge
set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm Lvm.QLink

def projectNat (l a : Nat) : Nat :=
  if l = 3 then a / 2^trimBits * 2^trimBits else a

theorem projectLane_toNat (l : Nat) (a : Word) :
    (projectLane l a).toNat = projectNat l a.toNat := by
  by_cases h : l = 3 <;> simp [projectLane, projectNat, h, wordLabel_toNat]

theorem projected_digest_slice {d : Digest} {ws : List Word} {a b : Nat}
    (source : d.toList = wordsBytes ((ws.drop b).take 4))
    (ha : a+4 ≤ ws.length) (hb : b+4 ≤ ws.length)
    (eq : ∀ l < 4, lw ws (a+l) = projectNat l (lw ws (b+l))) :
    wordsBytes ((ws.drop a).take 4) = (trimDigest d).toList := by
  have sourceWords : packBytes d.toList = (ws.drop b).take 4 := by
    rw [source,packBytes_wordsBytes]
  have sliced : (ws.drop a).take 4 = packBytes (trimDigest d).toList := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop,packBytes_digest_length]
      omega
    · intro k h1 h2
      have hk : k < 4 := lt_of_lt_of_le h1 (List.length_take_le _ _)
      have p := packed_trim_lane d k hk
      have p' := congrArg BitVec.toNat p
      rw [sourceWords, projectLane_toNat, lw_of_slice hk hb] at p'
      have value := eq k hk
      unfold lw at value
      rw [← lw_of_slice hk ha] at value
      have v := value.trans p'.symm
      rw [List.getD_eq_getElem _ _ h1,List.getD_eq_getElem _ _ h2] at v
      exact BitVec.eq_of_toNat_eq v
  rw [sliced,wordsBytes_pack_digest]

end Multiproof.TruncatedMerkle

end

set_option autoImplicit false

namespace Lvm6.Q

open RecursionFast Lvm Lvm.Replay Lvm.QLink Multiproof.TruncatedMerkle

/-! Soundness of the stream lanes for a schedule with explicit parent edges. -/

def GoodMapped (parent : Nat → Nat) (c : Digest) (tr : Trace) (i : ℕ) (e : PE6) : Prop :=
  (qOf tr i).size = e.len ∧
  match e.k with
  | .q0 => bl (qOf tr i) = q06
  | .seed => (bl (qOf tr i)).take 64 = (aOf tr 0).toList ++ c.toList
  | .fs st _ => (bl (qOf tr i)).take 32 = (aOf tr st).toList
  | .leaf => True
  | .node pd sh h lvl cap =>
    (if (posOf tr pd sh h >>> lvl) % 2 = 0 then (bl (qOf tr i)).take 32 else (bl (qOf tr i)).drop 32) =
        (trimDigest (aOf tr (parent i))).toList ∧
      match cap with
      | none => True
      | some (ce, co, path) => aOf tr i = digestAt (qOf tr ce) (co + 32 * (posOf tr pd sh h >>> path))

def LinkOkMapped (parent : Nat → Nat) (P : List PE6) (c : Digest) (tr : Trace) : Prop :=
  tr.length = P.length ∧ ∀ i < tr.length, GoodMapped parent c tr i (P.getD i default)

structure LaneLinkMapped (parent : Nat → Nat) (P : List PE6) (c : Digest) (ws : List Word) : Prop where
  size : hashedLen6 P ≤ 8 * ws.length
  c0 : lw ws 0 = lane0C
  c1 : lw ws 1 = lane1C6
  len : ∀ i, 1 ≤ i → i < P.length → lw ws (eLane6 P i) = (P.getD i default).len
  fs : ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g →
    ∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P st + l)
  seed : ∀ i < P.length, (P.getD i default).k = .seed →
    (∀ l < 4, lw ws (eLane6 P i + 1 + l) = lw ws (ansLane6 P 0 + l)) ∧
      wordsBytes ((ws.drop (eLane6 P i + 5)).take 4) = c.toList
  node : ∀ i < P.length, ∀ pd sh h lvl cap, (P.getD i default).k = .node pd sh h lvl cap →
    ∀ l < 4, lw ws ((if ansBit6 P ws pd (sh + lvl) then eLane6 P i + 5 else eLane6 P i + 1) + l) =
      projectNat l (lw ws (ansLane6 P (parent i) + l))
  cap : ∀ i < P.length, ∀ pd sh h lvl ce co path,
    (P.getD i default).k = .node pd sh h lvl (some (ce, co, path)) →
    ∀ l < 4, lw ws (eLane6 P i + 9 + l) =
      lw ws (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path) + l)

section
variable {P : List PE6} {c : Digest} {ws : List Word} {parent : Nat → Nat}

theorem take16_mapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).take 16 = enc64 lane0C ++ enc64 lane1C6 := by
  have h2 : 2 ≤ ws.length := by have := hL.size; have := hashedLen6_ge hS hP; omega
  have e : ws.take 2 = [ws.getD 0 0, ws.getD 1 0] := by
    rcases ws with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> simp_all
  rw [show (16 : ℕ) = 8 * 2 from rfl, wordsBytes_take, e, ← hL.c0, ← hL.c1]
  rfl

theorem byte0_mapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).head? = some tagTrace := by
  have h := congrArg List.head? (take16_mapped hS hP hL)
  rw [first16_6, List.head?_take] at h
  simpa [tagTrace] using h

/-- **The stream is the trace it encodes**: its first `hashedLen6 P` bytes are `tagTrace ::
traceBytes (decode6 P ws)`. -/
theorem stream_of_laneLinkMapped (hS : streamOkL6 P = true) (hP : 0 < P.length) (hL : LaneLinkMapped parent P c ws) :
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes (decode6 P ws) := by
  have hlen : hashedLen6 P ≤ (wordsBytes ws).length := by rw [wordsBytes_length]; exact hL.size
  have hw : WfAt (wordsBytes ws) 1 (lens6 P) := by
    refine wfAt_of _ _ _ fun i hi => ?_
    rw [lens6_length] at hi
    rw [lens6_getD]
    by_cases h0 : i = 0
    · subst h0
      rw [(plan0 hS hP).1]
      simp only [slenS, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
      rw [drop_take_of_take (m := 16) (by omega), take16_mapped hS hP hL, first16_6]; decide
    · have e := bOff6_eq hS (i := i) (by omega) (by omega)
      simp only [bOff6] at e
      rw [e, show (8 : ℕ) = 8 * 1 from rfl, wordsBytes_slice]
      have hb := hL.len i (by omega) hi
      have hle : eLane6 P i < ws.length := by
        have := eLane6_bound hS hL.size (i := i) (by omega) hi; omega
      rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hle, Option.toList_some]
      show wordBytes _ ++ [] = _
      rw [List.append_nil, wordBytes, ← hb, lw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hle,
        Option.getD_some]
  have ht := take_readEntries (wordsBytes ws) (lens6 P) 1 hw (by rw [← hashedLen6_eq]; exact hlen)
  rw [hashedLen6_eq, List.take_add, List.take_one, byte0_mapped hS hP hL, Option.toList_some, ht]
  rfl

/-- **`Q_link`'s lane conditions make the decoded trace a trace of the plan.** -/
theorem linkOkMapped_of_laneLinkMapped (hS : streamOkL6 P = true) (hL : LaneLinkMapped parent P c ws)
    (hP' : ∀ i < P.length, ∀ pd sh hh lvl cap, (P.getD i default).k = .node pd sh hh lvl cap → parent i < i) :
    LinkOkMapped parent P c (decode6 P ws) := by
  refine ⟨decode6_length P ws, fun i hi => ?_⟩
  rw [decode6_length] at hi
  have hw := hL.size
  have hE := streamOk6_entry hS hi
  have hP : 0 < P.length := by omega
  refine ⟨qOf_size6 P ws hi (hB6 hw hi), ?_⟩
  rcases he : P.getD i default with ⟨k, len⟩
  rw [he] at hE
  cases k with
  | q0 =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    show bl (qOf (decode6 P ws) 0) = q06
    rw [bl_qOf6 P ws hi, he]
    show ((wordsBytes ws).drop 9).take 7 = q06
    rw [drop_take_of_take (m := 16) (by omega), take16_mapped hS hP hL, first16_6]; decide
  | seed =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    show (bl (qOf (decode6 P ws) 1)).take 64 = (aOf (decode6 P ws) 0).toList ++ c.toList
    obtain ⟨ha, hc⟩ := hL.seed 1 hi (by rw [he])
    rw [aOf_lanes6 hS hw hP, show (64 : ℕ) = 8 * 8 from rfl, qOf_take6 hS (by omega) hi (by rw [he]; exact h64),
      wordsBytes_split, Nat.add_assoc, show 1 + 4 = 5 from rfl, hc]
    have := eLane6_bound hS hw (i := 1) le_rfl hi; rw [he] at this
    rw [slice_eq (by simp only at this; omega) (ansLane6_bound hS hw hP) ha]
  | fs st g =>
    simp only [entryOk6, Bool.and_eq_true, decide_eq_true_eq] at hE
    obtain ⟨⟨h32, hst⟩, h1⟩ := hE
    show (bl (qOf (decode6 P ws) i)).take 32 = (aOf (decode6 P ws) st).toList
    rw [aOf_lanes6 hS hw (by omega), show (32 : ℕ) = 8 * 4 from rfl, qOf_take6 hS h1 hi (by rw [he]; exact h32)]
    congr 1
    have := eLane6_bound hS hw h1 hi; rw [he] at this
    exact slice_eq (by simp only at this; omega) (ansLane6_bound hS hw (by omega)) (hL.fs i hi st g (by rw [he]))
  | leaf => trivial
  | node pd sh h lvl cap =>
    simp only [entryOk6, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨⟨⟨⟨⟨⟨h64, h2⟩, hlvl⟩, h128⟩, hpd⟩, hpd1⟩, hcap⟩ := hE
    subst h64
    have hb8 := eLane6_bound hS hw (i := i) (by omega) hi; rw [he] at hb8; simp only at hb8
    have hprior := hP' i hi pd sh h lvl cap (by rw [he])
    have hpb := ansLane6_bound hS hw (e := parent i) (by omega)
    refine ⟨?_, ?_⟩
    · show (if (posOf (decode6 P ws) pd sh h >>> lvl) % 2 = 0 then (bl (qOf (decode6 P ws) i)).take 32
        else (bl (qOf (decode6 P ws) i)).drop 32) = (trimDigest (aOf (decode6 P ws) (parent i))).toList
      have hbit := posOf_bit (decode6 P ws) pd sh h lvl hlvl
      rw [testBit_drawN hS hw (by omega) (by omega)] at hbit
      have hn := hL.node i hi pd sh h lvl cap (by rw [he])
      have source : (aOf (decode6 P ws) (parent i)).toList =
          wordsBytes ((ws.drop (ansLane6 P (parent i))).take 4) :=
        aOf_lanes6 hS hw (by omega)
      by_cases hab : ansBit6 P ws pd (sh + lvl)
      · rw [if_neg (by rw [hbit, hab]; decide), qOf_drop32_6 hS hw (by omega) hi (by rw [he])]
        simp only [hab, ite_true] at hn
        exact projected_digest_slice source (by omega) (by omega) hn
      · rw [if_pos (by rw [hbit]; simpa using hab)]
        conv_lhs => rw [show (32 : Nat) = 8*4 from rfl]
        rw [qOf_take6 hS (by omega) hi (n := 4) (by rw [he]; show 8*4 ≤ 64; omega)]
        simp only [hab, Bool.false_eq_true, ite_false] at hn
        exact projected_digest_slice source (by omega) (by omega) hn
    · rcases cap with _ | ⟨ce, co, path⟩
      · trivial
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcap
        obtain ⟨⟨⟨⟨⟨hco8, hph⟩, hco32⟩, hcob⟩, hce1⟩, hcei⟩ := hcap
        show aOf (decode6 P ws) i = digestAt (qOf (decode6 P ws) ce) (co + 32 * (posOf (decode6 P ws) pd sh h >>> path))
        have hidx : posOf (decode6 P ws) pd sh h >>> path = posL6 P ws pd (sh + path) (h - path) := by
          rw [posOf_shift _ _ _ _ _ hph]
          symm
          apply posL6_eq
          intro n h1 h2
          exact (testBit_drawN hS hw (e := pd) (by omega) (by omega)).symm
        have hidxlt : posL6 P ws pd (sh + path) (h - path) < 2 ^ (h - path) := posL6_lt _ _ _ _ _
        have hcb := eLane6_bound hS hw (i := ce) hce1 (by omega)
        have hlt : 32 * posL6 P ws pd (sh + path) (h - path) + 32 ≤ 32 * 2 ^ (h - path) := by
          have := Nat.mul_le_mul_left 32 (show posL6 P ws pd (sh + path) (h - path) + 1 ≤ 2 ^ (h - path) by omega)
          omega
        apply digest_ext
        rw [aOf_lanes6 hS hw hi, digestAt, Vector.toList_ofFn, hidx]
        have hq : (List.ofFn fun x : Fin 32 => (qOf (decode6 P ws) ce).get!
            (co + 32 * posL6 P ws pd (sh + path) (h - path) + x.val)) =
            wordsBytes ((ws.drop (eLane6 P ce + 1 + co / 8 + 4 * posL6 P ws pd (sh + path) (h - path))).take 4) := by
          rw [← wordsBytes_slice]
          refine List.ext_getElem (by simp [wordsBytes_length]; omega) fun x h1 h2 => ?_
          simp only [List.length_ofFn] at h1
          have hxb : co + 32 * posL6 P ws pd (sh + path) (h - path) + x < (P.getD ce default).len := by omega
          rw [List.getElem_ofFn, qOf_get6 hS hce1 (by omega) hxb, List.getElem_take, List.getElem_drop,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [wordsBytes_length]; omega),
            Option.getD_some]
          congr 1; omega
        rw [hq]
        congr 1
        refine slice_eq (by have := ansLane6_bound hS hw (e := i) hi; omega) (by omega) ?_
        intro l hl
        have := hL.cap i hi pd sh h lvl ce co path (by rw [he]) l hl
        simp only [ansLane6, show i ≠ 0 by omega, ite_false, he]
        exact this


end
end Lvm6.Q
