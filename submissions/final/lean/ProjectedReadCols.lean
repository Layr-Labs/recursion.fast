import ProjectedMachineLookup
import Lvm6XReadG

section
-- ProjectedRows
set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

def trimRegister : XIR :=
  .blk [.const crK trimBits, .op .shr rQ3 rQ3 crK, .op .shl rQ3 rQ3 crK]

theorem wf_trimRegister : WF trimRegister := by
  simp +decide [trimRegister,WF,Prim.dst,crK,rQ3]

theorem trimRegister_last (I : Array Word) (s : St) (hM : Inv s.M) :
    rd (semXIR I trimRegister s).M rQ3 = wordLabel (rd s.M rQ3) := by
  have size := hM.1
  simp only [regs] at size
  simp only [trimRegister,semXIR,runPrims,List.foldl,Prim.run,crK,rQ3]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only [rd_set_self,rd_set_ne]
  rfl

theorem trimRegister_targets (I : Array Word) (s : St) (hM : Inv s.M) (d : Digest)
    (h : [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3] = lanes d) :
    [rd (semXIR I trimRegister s).M rQ0,rd (semXIR I trimRegister s).M rQ1,
      rd (semXIR I trimRegister s).M rQ2,rd (semXIR I trimRegister s).M rQ3] = lanes (trimDigest d) := by
  have preserve (r : Nat) (hr : r = rQ0 ∨ r = rQ1 ∨ r = rQ2) :
      rd (semXIR I trimRegister s).M r = rd s.M r :=
    frame I _ s wf_trimRegister hM r (by rcases hr with rfl|rfl|rfl <;> decide)
      (by rcases hr with rfl|rfl|rfl <;>
        simp +decide [trimRegister,Writes,Prim.dst,crK,rQ3,rQ0,rQ1,rQ2])
  rw [trimRegister_last I s hM,preserve rQ0 (.inl rfl),preserve rQ1 (.inr (.inl rfl)),preserve rQ2 (.inr (.inr rfl))]
  rw [← lanesLabel_digest]
  exact congrArg lanesLabel h

def readFind (projected : Bool) (L : Log) (d : Digest) : Option (ByteArray × Digest) :=
  if projected then L.find? (fun e => decide (logicalAnswer e = d)) else xFindA L d

def readIdx (projected : Bool) (L : Log) (d : Digest) : Option Nat :=
  if projected then projectedIdx L d else ansIdx L d

def readLook (projected : Bool) (bX pL : Nat) : XIR :=
  if projected then lookProjectedIR bX pL else lookIR4 bX pL

theorem readFind_eq_idx (projected : Bool) (L : Log) (d : Digest) :
    readFind projected L d = (readIdx projected L d).bind fun k => L[k]? := by
  cases projected
  · exact xFindA_eq_ansIdx L d
  · simp only [readFind,readIdx,ite_true,projectedIdx]
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.find?_cons,List.findIdx?_cons] at ih ⊢
      by_cases h : logicalAnswer e = d
      · simp [h]
      · simp only [h,decide_false]
        rw [ih]
        cases L.findIdx? (fun e => decide (logicalAnswer e = d)) <;> simp

theorem readFind_some {b : Bool} {L : Log} {d : Digest} {k : Nat} (h : readIdx b L d = some k) :
    ∃ hk : k < L.length, readFind b L d = some L[k] := by
  have hk : k < L.length := by
    cases b
    · exact (ansIdx_lt h).1
    · exact (List.findIdx?_eq_some_iff_getElem.mp h).1
  exact ⟨hk,by rw [readFind_eq_idx,h,Option.bind_some,List.getElem?_eq_getElem hk]⟩

theorem readFind_none {b : Bool} {L : Log} {d : Digest} (h : readIdx b L d = none) :
    readFind b L d = none := by rw [readFind_eq_idx,h,Option.bind_none]

def readStep (projected : Bool) (L : Log) (p h : Nat) (d : Digest) : Option Digest :=
  (readFind projected L d).bind fun e =>
    if e.1.size = 64 then some (trimDigest (if p / 2^h % 2 = 0 then xWin e.1 0 else xWin e.1 32))
    else none

def readNode (projected : Bool) (bX pL : Nat) : XIR :=
  .ite crOk (.seq (readLook projected bX pL) (.ite rFd (.seq (crGet bX) (.seq (.blk crChkPs)
    (.ite crB (.seq (.blk crChildPs) (.seq crLd4 trimRegister)) (.blk [.const crOk 0])))) (.blk [.const crOk 0])))
    (.blk [])

theorem readLook_spec {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest) (fix : mode = true → trimDigest t = t)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    (∀ k, readIdx mode L t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (readIdx mode L t = none → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (readLook mode bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (readLook mode bX pL) s).M r = rd s.M r) := by
  cases mode
  · exact cr_look_spec hbX hbX2 hpL hD hX s hM hXs t hT
  · exact projected_cr_look_spec hbX hbX2 hpL hlabels hD hX s hM hXs t (fix rfl) hT

set_option maxHeartbeats 700000 in
theorem readNode_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {p h : ℕ}
    (hp : p < 2 ^ 62) (hh : h + 1 < 64) (hP : rd s.M crP = toWord p)
    (hH : rd s.M crHc = toWord (h + 1)) (hOk : rd s.M crOk = 1) {d : Digest}
    (fix : mode = true → trimDigest d = d) (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes d.toList) :
    (∀ d', readStep mode L p h d = some d' → rd (semXIR (crTape c π L) (readNode mode bX pL) s).M crOk = 1 ∧
      [rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ0,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ1,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ2,
        rd (semXIR (crTape c π L) (readNode mode bX pL) s).M rQ3] = packBytes d'.toList) ∧
    (readStep mode L p h d = none → rd (semXIR (crTape c π L) (readNode mode bX pL) s).M crOk = 0) := by
  set I := crTape c π L with hI
  have hs := hM.1
  simp only [regs] at hs
  rw [readNode, semXIR_ite, hOk, if_neg (by decide), semXIR_seq]
  obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ := readLook_spec hbX hbX2 hpL mode hlabels hD hX s hM hXs d fix hT
  have hP1 := (lk5 crP (by decide) (by decide)).trans hP
  have hH1 := (lk5 crHc (by decide) (by decide)).trans hH
  have hO1 := (lk5 crOk (by decide) (by decide)).trans hOk
  generalize semXIR I (readLook mode bX pL) s = s1 at lk1 lk2 lk3 lk4 hP1 hH1 hO1
  have hs1 := lk4.1
  simp only [regs] at hs1
  rw [semXIR_ite]
  cases hk : readIdx mode L d with
  | none =>
    have hn : readStep mode L p h d = none := by simp [readStep, readFind_none hk]
    rw [lk2 hk, if_pos rfl]
    refine ⟨fun d' h' => (by rw [hn] at h'; cases h'), fun _ => ?_⟩
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crOk]; (clear * - hs1; omega))
  | some k =>
    obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
    obtain ⟨hkL, hpre⟩ := readFind_some hk
    rw [hfd, if_neg (by decide)]
    have hxl := hD.posE_lt hkL
    have hsm := hD.small
    obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by (clear * - hb hkL hsm; omega))
      (by (clear * - hkL hxl; omega)) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2 hkL; omega)), hXs b hb, hxb])
    have fG : ∀ r, r = crOk ∨ r = crP ∨ r = crHc → rd (semXIR I (crGet bX) s1).M r = rd s1.M r :=
      fun r hr => frame I _ s1 (cr_wf_get (bX := bX)) lk4 r
        (by rcases hr with rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl <;>
          simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crOk, crP, crHc, or_false])
    have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
    rw [semXIR_seq]
    generalize semXIR I (crGet bX) s1 = s2 at g1 g2 fG hM2
    have hB := cr_chk_sem I s2 hM2
    rw [g2, cr_nodeFlag hD hkL] at hB
    have fC : ∀ r, r = crOk ∨ r = crP ∨ r = crHc ∨ r = crX →
        rd (semXIR I (.blk crChkPs) s2).M r = rd s2.M r :=
      fun r hr => frame I _ s2 cr_wf_chk hM2 r
        (by rcases hr with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl <;>
          simp +decide only [crChkPs, Writes, Prim.dst, crK, crB, crOk, crP, crHc, crX,
            List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
    have hM3 := inv_sem I cr_wf_chk hM2
    rw [semXIR_seq]
    generalize semXIR I (.blk crChkPs) s2 = s3 at hB fC hM3
    have hs3 := hM3.1
    simp only [regs] at hs3
    rw [semXIR_ite, hB]
    by_cases hC : L[k].1.size = 64
    · rw [decide_eq_true hC, if_neg bW_ne_zero]
      have hsome : readStep mode L p h d =
          some (trimDigest (if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32)) := by
        simp only [readStep, hpre, Option.bind_some, if_pos hC]
      refine ⟨fun d' h' => ?_, fun h' => by rw [hsome] at h'; cases h'⟩
      rw [hsome] at h'
      have target := Option.some.inj h'
      subst d'
      rw [semXIR_seq]
      have hA := cr_child_sem I s3 hM3 (x := posE4 pL L k) (p := p) (h := h) (by (clear * - hp hkL; omega)) hh
        (by rw [fC _ (.inr (.inr (.inr rfl))), g1])
        (by rw [fC _ (.inr (.inl rfl)), fG _ (.inr (.inl rfl)), hP1])
        (by rw [fC _ (.inr (.inr (.inl rfl))), fG _ (.inr (.inr rfl)), hH1])
      have hM4 := inv_sem I cr_wf_child hM3
      have hO4 : rd (semXIR I (.blk crChildPs) s3).M crOk = 1 := by
        rw [frame I _ s3 cr_wf_child hM3 crOk (by decide) (by
          simp +decide only [crChildPs, Writes, Prim.dst, crK, crB, crTA, crOk]), fC _ (.inl rfl),
          fG _ (.inl rfl), hO1]
      generalize semXIR I (.blk crChildPs) s3 = s4 at hA hM4 hO4
      have hbt : p / 2 ^ h % 2 ≤ 1 := by (clear * - hkL; omega)
      rw [semXIR_seq]
      let picked := if p / 2 ^ h % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32
      let loaded := semXIR I crLd4 s4
      have valid := inv_sem I cr_wf_ld4 hM4
      have output : [rd loaded.M rQ0, rd loaded.M rQ1, rd loaded.M rQ2, rd loaded.M rQ3] = lanes picked := by
        rw [show loaded = semXIR I crLd4 s4 from rfl,
          cr_ld4_sem I s4 hM4 (by (clear * - hkL hxl hC hbt; omega)) hA]
        exact cr_child_words hD hkL hC hbt
      refine ⟨?_, trimRegister_targets I loaded valid picked output⟩
      rw [frame I _ loaded wf_trimRegister valid crOk (by decide) (by
        simp +decide [trimRegister,Writes,Prim.dst,crK,rQ3,crOk])]
      unfold loaded
      rw [frame I _ s4 cr_wf_ld4 hM4 crOk (by decide) (by
        simp +decide only [crLd4, Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, crOk, or_false])]
      exact hO4
    · rw [decide_eq_false hC, if_pos bW_false]
      have hnone : readStep mode L p h d = none := by
        simp only [readStep, hpre, Option.bind_some, if_neg hC]
      refine ⟨fun d' h' => (by rw [hnone] at h'; cases h'), fun _ => ?_⟩
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      exact rd_set_self (by simp only [crOk]; (clear * - hkL hs3; omega))

def ReadWalk (target : Option Digest) (M : Mem) : Prop :=
  (rd M crOk = 1 ∧ ∃ d, [rd M rQ0,rd M rQ1,rd M rQ2,rd M rQ3] = lanes d ∧ target = some d) ∨
  (rd M crOk = 0 ∧ target = none)

def readLeaf (mode : Bool) (bX pL : Nat) : XIR :=
  .seq (.blk [.const crQe 0]) (.ite crOk (.seq (readLook mode bX pL) (.ite rFd (.seq (crGet bX)
    (.blk [.op .or crQe crQn crQn])) (.blk []))) (.blk []))

theorem readLeaf_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (target : Option Digest)
    (hW : ReadWalk target s.M)
    (fixed : ∀ d, target = some d → mode = true → trimDigest d = d) :
    ∃ ql < 2^64, rd (semXIR (crTape c π L) (readLeaf mode bX pL) s).M crQe = toWord ql ∧
      ∀ t, crCpW (crTape c π L) (rd (semXIR (crTape c π L) (readLeaf mode bX pL) s).M crX) ql t =
        crLeafW ((target.bind (readFind mode L)).map fun e => xQb e.1) t := by
  set I := crTape c π L with hI
  have hs := hM.1
  simp only [regs] at hs
  rw [readLeaf, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const crQe 0]) (by simp +decide only [WF, Prim.dst, crQe]) hM
  have hQ0 : rd (semXIR I (.blk [.const crQe 0]) s).M crQe = toWord 0 := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_self (by simp only [crQe]; (clear * - hs; omega))
  have fr0 : ∀ r, r ≠ crQe → rd (semXIR I (.blk [.const crQe 0]) s).M r = rd s.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  have hXs0 : ∀ a < L.length, rd (semXIR I (.blk [.const crQe 0]) s).M (bX + a) = Xi a :=
    fun a ha => by rw [fr0 _ (by simp only [crQe, regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha]
  have hW0 : ReadWalk target (semXIR I (.blk [.const crQe 0]) s).M := by
    unfold ReadWalk at hW ⊢
    rw [fr0 crOk (by decide), fr0 rQ0 (by decide), fr0 rQ1 (by decide), fr0 rQ2 (by decide),
      fr0 rQ3 (by decide)]
    exact hW
  generalize semXIR I (.blk [.const crQe 0]) s = s0 at hM0 hQ0 hXs0 hW0
  have hs0 := hM0.1
  simp only [regs] at hs0
  rw [semXIR_ite]
  rcases hW0 with ⟨hOk, d, hT, hc⟩ | ⟨hOk, hc⟩
  · rw [hOk, if_neg (by decide), semXIR_seq]
    rw [hc, Option.bind_some]
    obtain ⟨lk1, lk2, lk3, lk4, lk5⟩ :=
      readLook_spec hbX hbX2 hpL mode hlabels hD hX s0 hM0 hXs0 d (fixed d hc) hT
    have hQ1 := (lk5 crQe (by decide) (by decide)).trans hQ0
    generalize semXIR I (readLook mode bX pL) s0 = s1 at lk1 lk2 lk3 lk4 hQ1
    have hs1 := lk4.1
    simp only [regs] at hs1
    rw [semXIR_ite]
    cases hk : readIdx mode L d with
    | none =>
      rw [lk2 hk, if_pos rfl, readFind_none hk]
      refine ⟨0, by norm_num, hQ1, fun t => ?_⟩
      simp [crCpW_zero, crLeafW_none]
    | some k =>
      obtain ⟨b, hb, hlo, hfd, hxb⟩ := lk1 k hk
      obtain ⟨hkL, hpre⟩ := readFind_some hk
      rw [hfd, if_neg (by decide), hpre, Option.map_some]
      have hxl := hD.posE_lt hkL
      have hsm := hD.small
      have hq := hD.hq _ (List.getElem_mem hkL)
      obtain ⟨g1, g2⟩ := cr_get_sem hbX hbX2 hpL I s1 lk4 (b := b) (x := posE4 pL L k) (by (clear * - hb hkL hsm; omega))
        (by (clear * - hkL hxl hq; omega)) hlo (by rw [lk3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2 hkL; omega)), hXs0 b hb, hxb])
      have hM2 := inv_sem I (cr_wf_get (bX := bX)) lk4
      rw [semXIR_seq]
      generalize semXIR I (crGet bX) s1 = s2 at g1 g2 hM2
      have hs2 := hM2.1
      simp only [regs] at hs2
      refine ⟨L[k].1.size, hq, ?_, fun t => ?_⟩
      · simp only [semXIR, runPrims, List.foldl, Prim.run]
        rw [rd_set_self (by simp only [crQe]; (clear * - hkL hs2; omega)), g2, cr_tp_len hD hkL, or_self_eval]
      · have e : rd (semXIR I (.blk [.op .or crQe crQn crQn]) s2).M crX =
            toWord (posE4 pL L k) := by
          simp only [semXIR, runPrims, List.foldl, Prim.run]
          rw [rd_set_ne (by decide), g1]
        rw [e, cr_cpW_entry hD hkL t]
  · rw [hOk, if_pos rfl]
    rw [hc, Option.bind_none, Option.map_none]
    refine ⟨0, by norm_num, by
      show rd (runPrims [] s0.M) crQe = _
      rw [runPrims_nil, hQ0], fun t => ?_⟩
    rw [crCpW_zero, crLeafW_none]

theorem wf_readLook (mode : Bool) (bX pL : Nat) : WF (readLook mode bX pL) := by
  cases mode
  · exact cr_wf_look bX pL
  · exact wf_lookProjectedIR bX pL

theorem nw_readLook (mode : Bool) (bX pL : Nat) {r : Nat} (hr : 117 ≤ r) :
    ¬ Writes (readLook mode bX pL) r := by
  cases mode
  · exact cr_look_nw bX pL (.inl hr)
  · exact nw_lookProjectedIR bX pL hr

theorem wf_readNode (mode : Bool) (bX pL : Nat) : WF (readNode mode bX pL) := by
  simp +decide [readNode, WF, wf_readLook, cr_wf_get, cr_wf_chk, cr_wf_child,
    cr_wf_ld4, wf_trimRegister,Prim.dst,crOk]

theorem nw_readNode (mode : Bool) (bX pL : Nat) {r : Nat} (hr : r = crP ∨ r = crWA ∨ r = crHc) :
    ¬ Writes (readNode mode bX pL) r := by
  have keep := nw_readLook mode bX pL (show 117 ≤ r by rcases hr with rfl|rfl|rfl <;> decide)
  rcases hr with rfl|rfl|rfl <;>
    simp only [crP,crWA,crHc] at keep <;>
    simp +decide [readNode, Writes, keep, crGet, crChkPs, crChildPs, crLd4, trimRegister,
      Prim.dst, crK, crAd, crX, crQn, crTA, crB, crOk, rQ0,rQ1,rQ2,rQ3,crP,crWA,crHc]

def followPath (L : Log) : Bool → Nat → Nat → Digest → Option Digest
  | _, 0, _, d => some d
  | projected, n+1, p, d => (readStep projected L p n d).bind (followPath L true n p)

def walkPath (bX pL : Nat) : Bool → Nat → XIR
  | _, 0 => .blk []
  | projected, n+1 =>
    .seq (.blk [.const crHc (toWord (n+1))])
      (.seq (readNode projected bX pL) (walkPath bX pL true n))

theorem readStep_fixed (mode : Bool) (L : Log) (p n : Nat) (d a : Digest)
    (h : readStep mode L p n d = some a) : trimDigest a = a := by
  unfold readStep at h
  cases hf : readFind mode L d with
  | none => simp [hf] at h
  | some e =>
    by_cases he : e.1.size = 64
    · simp only [hf,Option.bind_some,ite_eq_left he,Option.some.injEq] at h
      rw [← h,trimDigest_idempotent]
    · simp [hf,he] at h

theorem followPath_fixed (L : Log) (mode : Bool) (n p : Nat) (d a : Digest)
    (success : followPath L mode (n+1) p d = some a) : trimDigest a = a := by
  induction n generalizing mode d with
  | zero =>
    cases step : readStep mode L p 0 d with
    | none => simp [followPath, step] at success
    | some b =>
      have eq : b = a := by simpa only [followPath,step,Option.bind_some,Option.some.injEq] using success
      rw [← eq]
      exact readStep_fixed mode L p 0 d b step
  | succ n ih =>
    obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp success
    exact ih true b tail

theorem loK_readLook (mode : Bool) (bX pL : Nat) : LoK (readLook mode bX pL) := by
  cases mode
  · exact cr_loK_look bX pL
  · have old := cr_loK_look bX pL
    rw [lookIR4_eq] at old
    refine ⟨old.1,old.2.1,?_⟩
    simp +decide [foundProjectedIR,eqProjectedWord,eqTWord,aposIR,ceil8Ps,LoK,Prim.dst,regs,
      rKc,rAd,rX,rPa,rFd,rKa,rH,rQL,rT2]

theorem loK_readNode (mode : Bool) (bX pL : Nat) : LoK (readNode mode bX pL) := by
  simp +decide [readNode,LoK,loK_readLook,crGet,crChkPs,crChildPs,crLd4,trimRegister,
    Prim.dst,regs,crK,crAd,crX,crQn,crTA,crB,crOk,rQ0,rQ1,rQ2,rQ3]

theorem readNode_walk {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60) (mode : Bool)
    (hlabels : (L.map logicalAnswer).Nodup)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    {p h : Nat} (hp : p < 2^62) (hh : h+1 < 64) (hP : rd s.M crP = toWord p)
    (hH : rd s.M crHc = toWord (h+1)) {target : Option Digest}
    (prev : ReadWalk target s.M)
    (fix : ∀ d, target = some d → mode = true → trimDigest d = d) :
    ReadWalk (target.bind (readStep mode L p h))
      (semXIR (crTape c π L) (readNode mode bX pL) s).M := by
  rcases prev with ⟨ok,d,words,found⟩ | ⟨miss,absent⟩
  · rw [found,Option.bind_some]
    have step := readNode_sem hbX hbX2 hpL mode hlabels hD hX s hM hXs hp hh hP hH ok (fix d found) words
    cases next : readStep mode L p h d with
    | none => exact Or.inr ⟨step.2 next,rfl⟩
    | some a => exact Or.inl ⟨(step.1 a next).1,a,(step.1 a next).2,rfl⟩
  · rw [absent,Option.bind_none]
    right
    rw [readNode,semXIR_ite,miss,ite_eq_left rfl]
    exact ⟨by simpa [semXIR,runPrims] using miss,rfl⟩

theorem walkPath_sem {bX pL : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2^60) (hpL : pL ≤ 2^60)
    (hlabels : (L.map logicalAnswer).Nodup)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {p : Nat} (hp : p < 2^62) :
    ∀ (n : Nat), n < 64 → ∀ (mode : Bool) (target : Option Digest) (s : St),
      Inv s.M → (∀ a < L.length, rd s.M (bX+a) = Xi a) → rd s.M crP = toWord p →
      ReadWalk target s.M → (∀ d, target = some d → mode = true → trimDigest d = d) →
      let after := semXIR (crTape c π L) (walkPath bX pL mode n) s
      Inv after.M ∧ ReadWalk (target.bind (followPath L mode n p)) after.M ∧
      (∀ x, regs ≤ x → rd after.M x = rd s.M x) ∧
      rd after.M crP = rd s.M crP ∧ rd after.M crWA = rd s.M crWA := by
  intro n
  induction n with
  | zero =>
    intro hn mode target s inv indexed hp0 state fix
    simpa [walkPath,followPath,semXIR,runPrims] using
      (show Inv s.M ∧ ReadWalk target s.M ∧ (∀ x, regs ≤ x → rd s.M x = rd s.M x) ∧
        rd s.M crP = rd s.M crP ∧ rd s.M crWA = rd s.M crWA from
        ⟨inv,state,fun _ _ => rfl,rfl,rfl⟩)
  | succ n ih =>
    intro hn mode target s inv indexed hp0 state fix
    let I := crTape c π L
    let setHeight : XIR := .blk [.const crHc (toWord (n+1))]
    let head := semXIR I setHeight s
    let mid := semXIR I (readNode mode bX pL) head
    have wfHeight : WF setHeight := by simp +decide [setHeight,WF,Prim.dst,crHc]
    have invHead : Inv head.M := inv_sem I wfHeight inv
    have keeps (r : Nat) (ne : crHc ≠ r) : rd head.M r = rd s.M r := by
      exact rd_set_ne ne
    have hHead : rd head.M crHc = toWord (n+1) := by
      have size := inv.1
      exact rd_set_self (by change 119 < s.M.size; change 256 ≤ s.M.size at size; omega)
    have stateHead : ReadWalk target head.M := by
      unfold ReadWalk at state ⊢
      rwa [keeps crOk (by decide),keeps rQ0 (by decide),keeps rQ1 (by decide),
        keeps rQ2 (by decide),keeps rQ3 (by decide)]
    have dataHead : ∀ a < L.length, rd head.M (bX+a) = Xi a := by
      intro a ha
      rw [keeps _ (by change 119 ≠ bX+a; change 256 ≤ bX at hbX; omega),indexed _ ha]
    have proofHead := readNode_walk hbX hbX2 hpL mode hlabels hD hX head invHead dataHead
      hp hn ((keeps _ (by decide)).trans hp0) hHead stateHead fix
    have invMid : Inv mid.M := inv_sem I (wf_readNode ..) invHead
    have keepHeap (r : Nat) (hr : regs ≤ r) : rd mid.M r = rd s.M r := by
      rw [hframeK I _ head (loK_readNode ..) r hr]
      exact keeps _ (by change 119 ≠ r; change 256 ≤ r at hr; omega)
    have keepRegs (r : Nat) (hr : r = crP ∨ r = crWA) : rd mid.M r = rd s.M r := by
      rw [frame I _ head (wf_readNode ..) invHead _ (by rcases hr with rfl|rfl <;> decide)
        (nw_readNode mode bX pL (hr.elim Or.inl (fun t => Or.inr (Or.inl t))))]
      exact keeps r (by rcases hr with rfl|rfl <;> decide)
    have nextIndex : ∀ j < L.length, rd mid.M (bX+j) = Xi j :=
      fun j hj => (keepHeap _ (by omega)).trans (indexed _ hj)
    have nextFix : ∀ d, target.bind (readStep mode L p n) = some d →
        true = true → trimDigest d = d := by
      intro d ok _
      obtain ⟨a, _, done⟩ := Option.bind_eq_some_iff.mp ok
      exact readStep_fixed mode L p n a d done
    obtain ⟨valid,found,heap,regP,regWA⟩ := ih (by omega) true _
      mid invMid nextIndex ((keepRegs _ (.inl rfl)).trans hp0) proofHead nextFix
    simp only [walkPath,semXIR_seq]
    refine ⟨valid,?_,fun x hx => (heap x hx).trans (keepHeap x hx),
      regP.trans (keepRegs _ (.inl rfl)), regWA.trans (keepRegs _ (.inr rfl))⟩
    have bind : target.bind (followPath L mode (n+1) p) =
        (target.bind (readStep mode L p n)).bind (followPath L true n p) := by
      rw [Option.bind_assoc]
      rfl
    rw [bind]
    exact found

end Multiproof.TruncatedMerkle

end

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

theorem wf_readLeaf (mode : Bool) (bX pL : Nat) : WF (readLeaf mode bX pL) := by
  simp +decide [readLeaf, crGet, WF, Prim.dst, crK, crAd, crX, crQn, crQe, wf_readLook]

theorem loK_readLeaf (mode : Bool) (bX pL : Nat) : LoK (readLeaf mode bX pL) := by
  simp +decide [readLeaf, crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn, crQe, loK_readLook]

theorem nw_readLeaf (mode : Bool) (bX pL : Nat) {r : Nat}
    (hr : r = crP ∨ r = crWA) : ¬ Writes (readLeaf mode bX pL) r := by
  have hl := nw_readLook mode bX pL (show 117 ≤ r by rcases hr with rfl | rfl <;> decide)
  simp only [readLeaf, Writes, not_or]
  refine ⟨?_, ⟨hl, ?_⟩, ?_⟩ <;>
    rcases hr with rfl | rfl <;>
    simp +decide [crGet, Writes, Prim.dst, crK, crAd, crX, crQn, crQe, crP, crWA]

def projectedPos (bX pL capW D z occ : ℕ) : XIR :=
  .seq (.seq (.blk (crCapGPs capW D)) crLd4) (.seq (.blk [.const crOk 1])
    (.seq (walkPath bX pL false D) (.seq (readLeaf (decide (0 < D)) bX pL) (.seq (crCopyG z occ)
      (.blk [.op .add crP crP cOne])))))

def projectedRead (D : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : Option (List UInt8) :=
  (cap[p / 2 ^ D]?).bind fun v => ((followPath L false D p v).bind (readFind (decide (0 < D)) L)).map
    fun e => xQb e.1


def projectedReadIR (bX pL capW wB nPos D z occ : Nat) : XIR :=
  .seq (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord nPos)])
    (.loopK crCp crNp (toWord nPos) (projectedPos bX pL capW D z occ))

def projectedRow (ht lv z occ : Nat) (L : Log) (cap : List Digest) (p : Nat) : List BF64 :=
  List.replicate z 0 ++ xRowOf decLE occ ((projectedRead (ht - lv) L cap (p % 2 ^ ht)).getD [])

theorem projectedRow_word {ht lv z occ : Nat} (L : Log) (cap : List Digest) {p : Nat}
    (hp : p < 2 ^ ht) {t : Nat} (ht' : t < z + occ) :
    wK (crGRowW z (projectedRead (ht - lv) L cap p) t) = (projectedRow ht lv z occ L cap p).getD t 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [projectedRow,xRowOf] using ht')]
  simp only [projectedRow, Nat.mod_eq_of_lt hp, xRowOf, crGRowW]
  rw [List.getElem_append]
  split_ifs with h1 h2 h2
  · simp; rfl
  · simp only [List.length_replicate] at h2
    omega
  · simp only [List.length_replicate] at h2
    omega
  · simp [wK_crLeafW]

section PosG
variable {nPos D z occ : ℕ}
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL

/-- **One position**: the row of position `p` at `a … a + z + occ − 1`; `crP := p + 1`,
`crWA := a + (z + occ)`; every other heap cell kept. -/
theorem projectedPos_sem (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    {p a : ℕ} (hp : p < nPos) (hP : rd s.M crP = toWord p) (hA : rd s.M crWA = toWord a)
    (ha : regs ≤ a) (ha2 : a + (z + occ) + 2 < 2 ^ 64) (hsz : a + (z + occ) ≤ s.M.size) :
    (∀ t < (z + occ), rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M (a + t) =
      crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < a ∨ a + (z + occ) ≤ y) →
      rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M ∧
    rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M crWA = toWord (a + (z + occ)) ∧
    rd (semXIR (crTape c π L) (projectedPos bX pL capW D z occ) s).M crP = toWord (p + 1) := by
  set I := crTape c π L with hI
  have hpc : p / 2 ^ D < cap.length := hcl p hp
  have hs := hM.1
  simp only [regs] at hs
  -- the cap node
  have wf1 : WF (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, WF,
    Prim.dst, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_wf_ld4⟩
  have lo1 : Lo (.seq (.blk (crCapGPs capW D)) crLd4) := ⟨by simp +decide only [crCapGPs, Lo,
    Prim.dst, regs, crK, crB, crTA, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, forall_eq,
    or_false, and_true], cr_lo_ld4⟩
  have q1 := crG_capLd_sem I s hM hD64 hcw hcap (by (clear * - hn hp; omega)) hpc hP
  have hH1 := hframe I _ s lo1
  have f1 : ∀ r, r = crP ∨ r = crWA → rd (semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s).M r =
      rd s.M r := fun r hr => frame I _ s wf1 hM r (by rcases hr with rfl | rfl <;> decide)
    (by rcases hr with rfl | rfl <;>
      simp +decide only [crCapGPs, crLd4, Writes, Prim.dst, crK, crB, crTA, rQ0, rQ1, rQ2, rQ3,
        crP, crWA, List.mem_cons, List.mem_nil_iff, exists_eq_or_imp, exists_eq_left, or_false])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.blk (crCapGPs capW D)) crLd4) s
  rw [projectedPos, semXIR_seq]
  generalize semXIR I (.seq (.blk (crCapGPs capW D)) crLd4) s = s1 at q1 hH1 f1 hM1 hsz1
  have wf2 : WF (.blk [.const crOk 1]) := by simp +decide [WF, Prim.dst, crOk]
  have hs1 := hM1.1
  simp only [regs] at hs1
  have r2 : ∀ r, r ≠ crOk →
      rd (semXIR I (.blk [.const crOk 1]) s1).M r = rd s1.M r :=
    fun r hr => rd_set_ne (Ne.symm hr)
  have o2 : rd (semXIR I (.blk [.const crOk 1]) s1).M crOk = 1 :=
    rd_set_self (by simp only [crOk]; omega)
  have hM2 := inv_sem I wf2 hM1
  have hsz2 := size_sem I (.blk [.const crOk 1]) s1
  rw [semXIR_seq]
  generalize semXIR I (.blk [.const crOk 1]) s1 = s2 at r2 o2 hM2 hsz2
  have hW2 : ReadWalk (some cap[p / 2 ^ D]) s2.M := by
    refine .inl ⟨o2, cap[p / 2 ^ D], ?_, rfl⟩
    rw [r2 rQ0 (by decide), r2 rQ1 (by decide),
      r2 rQ2 (by decide), r2 rQ3 (by decide)]
    exact q1
  have hH2 : ∀ y, regs ≤ y → rd s2.M y = rd s.M y := fun y hy => by
    rw [r2 y (by simp only [crOk, regs] at *; (clear * - hy; omega)),
      hH1 y hy]
  have hP2 : rd s2.M crP = toWord p := by
    rw [r2 _ (by decide), f1 _ (.inl rfl), hP]
  have hA2 : rd s2.M crWA = toWord a := by
    rw [r2 _ (by decide), f1 _ (.inr rfl), hA]
  let target := followPath L false D p cap[p / 2 ^ D]
  obtain ⟨n2, n1, hHeap, hPos, hAddr⟩ := walkPath_sem hbX hbX2 hpL hlabels hD hX
    (by (clear * - hn hp; omega)) D hD64 false (some cap[p / 2 ^ D]) s2 hM2
    (fun j hj => by rw [hH2 _ (by omega), hXs j hj]) hP2 hW2 (by simp)
  change ReadWalk target _ at n1
  have fixTarget : ∀ d, target = some d → decide (0 < D) = true → trimDigest d = d := by
    intro d hd mode
    cases D with
    | zero => simp at mode
    | succ n => exact followPath_fixed L false n p _ d hd
  have hH3 y hy := (hHeap y hy).trans (hH2 y hy)
  have hP3 := hPos.trans hP2
  have hA3 := hAddr.trans hA2
  have hsz3 := size_sem I (walkPath bX pL false D) s2
  rw [semXIR_seq]
  generalize semXIR I (walkPath bX pL false D) s2 = s3 at n1 n2 hH3 hP3 hA3 hsz3
  -- the leaf
  obtain ⟨ql, hql, c1, c2⟩ := readLeaf_sem hbX hbX2 hpL (decide (0 < D)) hlabels hD hX s3 n2 (fun a' ha' => by
    rw [hH3 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a' ha']) target n1 fixTarget
  have hH4 := hframeK I (readLeaf (decide (0 < D)) bX pL) s3 (loK_readLeaf ..)
  have hP4 : rd (semXIR I (readLeaf (decide (0 < D)) bX pL) s3).M crP = toWord p := by
    rw [frame I _ s3 (wf_readLeaf ..) n2 crP (by decide)
      (nw_readLeaf _ _ _ (.inl rfl)), hP3]
  have hA4 : rd (semXIR I (readLeaf (decide (0 < D)) bX pL) s3).M crWA = toWord a := by
    rw [frame I _ s3 (wf_readLeaf ..) n2 crWA (by decide)
      (nw_readLeaf _ _ _ (.inr rfl)), hA3]
  have hM4 := inv_sem I (wf_readLeaf (decide (0 < D)) bX pL) n2
  have hsz4 := size_sem I (readLeaf (decide (0 < D)) bX pL) s3
  rw [semXIR_seq]
  generalize semXIR I (readLeaf (decide (0 < D)) bX pL) s3 = s4 at c1 c2 hH4 hP4 hA4 hM4 hsz4
  -- the copy
  obtain ⟨k1, k2, k3, k4, k5⟩ := crCopyG_sem I s4 hM4 hql ho ha ha2 (by (clear * - hsz hsz1 hsz2 hsz3 hsz4; omega)) rfl c1 hA4
  rw [semXIR_seq]
  generalize semXIR I (crCopyG z occ) s4 = s5 at k1 k2 k3 k4 k5
  have hs5 := k3.1
  simp only [regs] at hs5
  have hc5 : rd s5.M cOne = 1 := k3.2 0 (by decide)
  have wf6 : WF (.blk [.op .add crP crP cOne]) := by simp +decide only [WF, Prim.dst, crP]
  have r6 : ∀ r, r ≠ crP → rd (semXIR I (.blk [.op .add crP crP cOne]) s5).M r = rd s5.M r :=
    fun r hr => by
      simp only [semXIR, runPrims, List.foldl, Prim.run]; exact rd_set_ne (Ne.symm hr)
  refine ⟨fun t ht => ?_, fun y hy1 hy2 => ?_, inv_sem I wf6 k3, ?_, ?_⟩
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - ha; omega)), k1 t ht, crCpRowG, crGRowW]
    split_ifs
    · rfl
    · rw [c2, projectedRead, List.getElem?_eq_getElem hpc]; rfl
  · rw [r6 _ (by simp only [crP, regs] at *; (clear * - hy1; omega)), k2 y hy1 hy2, hH4 y hy1, hH3 y hy1]
  · rw [r6 _ (by decide), k4]
  · simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [crP]; (clear * - hs5; omega)), k5, hP4, hc5, add_one_toWord]

/-- **The position loop**: `m` positions from `j` fill their rows (`z` zero words, then the leaf words) at
`wB + (z + occ) q`. -/
theorem projectedPos_loop (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    {capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nPos → Inv s.M → bX ≤ s.M.size →
      (∀ a < L.length, rd s.M (bX + a) = Xi a) → rd s.M crP = toWord j →
      rd s.M crWA = toWord (wB + (z + occ) * j) →
      (∀ q, j ≤ q → q < j + m → ∀ t < (z + occ),
        rd (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M (wB + (z + occ) * q + t) =
          crGRowW z (projectedRead D L cap q) t) ∧
      (∀ y, regs ≤ y → (y < wB + (z + occ) * j ∨ wB + (z + occ) * (j + m) ≤ y) →
        rd (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M y = rd s.M y) ∧
      Inv (iterL (semXIR (crTape c π L) (projectedPos bX pL capW D z occ)) crCp m s).M
  | 0, j, s, _, hM, _, _, _, _ => ⟨fun q h1 h2 => by omega, fun _ _ _ => rfl, hM⟩
  | m + 1, j, s, hjm, hM, hsz, hXs, hP, hA => by
    set I := crTape c π L
    have e1 : (z + occ) * (j + 1) = (z + occ) * j + (z + occ) := Nat.mul_succ (z + occ) j
    have hmj : (z + occ) * (j + 1) ≤ (z + occ) * nPos := Nat.mul_le_mul_left _ (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega))
    obtain ⟨b1, b2, b3, b4, b5⟩ := projectedPos_sem (z := z) (occ := occ) hbX hbX2 hpL hlabels hD hX s hM hXs hcl hcw hn hD64 ho hcap (p := j)
      (a := wB + (z + occ) * j) (by (clear * - j nPos D z occ bX pL capW wB cap m s hjm; omega)) hP hA (by (clear * - wB z occ j nPos D bX pL capW cap hwB m s; omega)) (by (clear * - wB z occ j nPos D bX pL hbX2 capW cap hwB2 m s e1 hmj; omega)) (by (clear * - wB z occ j s nPos D bX pL capW cap hwB2 m hsz e1 hmj; omega))
    have hM' : Inv (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M := inv_decS b3 (by decide)
    have dk : ∀ r, r ≠ crCp → rd (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M r =
        rd (semXIR I (projectedPos bX pL capW D z occ) s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hy : ∀ y, regs ≤ y → y ≠ crCp := fun y hy => by simp only [crCp, regs] at *; (clear * - y nPos D z occ bX pL capW wB cap m j s hy; omega)
    have hsz' : bX ≤ (decS crCp (semXIR I (projectedPos bX pL capW D z occ) s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    obtain ⟨d1, d2, d3⟩ := projectedPos_loop hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 m (j + 1) _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s hjm; omega)) hM'
      hsz'
      (fun a ha => by
        rw [dk _ (hy _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega))),
          b2 _ (by simp only [regs] at hbX ⊢; (clear * - bX a nPos D z occ c π L pL hbX hbX2 capW wB cap m j s; omega)) (.inr (by (clear * - wB z occ j bX a nPos D c π L pL capW cap hwB2 m s e1 hmj; omega))), hXs a ha])
      (by rw [dk _ (by decide), b5])
      (by rw [dk _ (by decide), b4, e1, Nat.add_assoc])
    have e3 : (z + occ) * (j + 1 + m) = (z + occ) * (j + (m + 1)) := by
      rw [show j + 1 + m = j + (m + 1) by (clear * - j m nPos D z occ c π L bX pL capW wB cap s; omega)]
    rw [e3] at d2
    simp only [iterL]
    refine ⟨fun q h1 h2 t ht => ?_, fun y hy1 hy2 => ?_, d3⟩
    · by_cases hq : q = j
      · subst hq
        rw [d2 _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega)) (.inl (by (clear * - wB z occ q t nPos D c π L bX pL capW cap m s ht e1; omega))), dk _ (hy _ (by simp only [regs] at hwB ⊢; (clear * - wB z occ q t nPos D c π L bX pL capW cap hwB m s; omega))), b1 t ht]
      · exact d1 q (by (clear * - j q nPos D z occ c π L bX pL capW wB cap m s h1 t hq; omega)) (by (clear * - q j m nPos D z occ c π L bX pL capW wB cap s h2 t; omega)) t ht
    · have h2 : y < wB + (z + occ) * (j + 1) ∨ wB + (z + occ) * (j + (m + 1)) ≤ y := by
        rcases hy2 with h | h
        · exact .inl (by rw [e1]; (clear * - y wB z occ j nPos D c π L bX pL capW cap ho m s e1 h; omega))
        · exact .inr h
      have h3 : y < wB + (z + occ) * j ∨ wB + (z + occ) * j + (z + occ) ≤ y := by
        rcases hy2 with h | h
        · exact .inl h
        · refine .inr (le_trans ?_ h)
          rw [Nat.add_assoc, ← e1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by (clear * - j m nPos D z occ c π L bX pL capW wB cap s y; omega))) _
      rw [d2 _ hy1 h2, dk _ (hy _ hy1), b2 _ hy1 h3]

/-- **The column reads on a sorted index**: `projectedReadIR bX pL capW wB nPos D z occ` stores at `wB + (z + occ) p + t`
row word `t` of the reading at position `p < nPos` and keeps every heap cell outside `[wB, wB + (z + occ) nPos)`. -/
theorem projectedReadIR_sem4 (hlabels : (L.map logicalAnswer).Nodup) (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) {capW wB : ℕ}
    {cap : List Digest} (hcl : ∀ q < nPos, q / 2 ^ D < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : nPos < 2 ^ 62) (hD64 : D < 64) (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (crTape c π L).getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * nPos ≤ bX) (hsz : bX ≤ s.M.size) :
    (∀ p < nPos, ∀ t < (z + occ),
      rd (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M (wB + (z + occ) * p + t) =
        crGRowW z (projectedRead D L cap p) t) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * nPos ≤ y) →
      rd (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M y = rd s.M y) ∧
    Inv (semXIR (crTape c π L) (projectedReadIR bX pL capW wB nPos D z occ) s).M := by
  set I := crTape c π L
  have hs := hM.1
  simp only [regs] at hs
  have wf0 : WF (.blk [.const crP 0, .const crWA (toWord wB), .const crNp (toWord (nPos))]) := by
    simp +decide only [WF, Prim.dst, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true]
  have r0 : rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crP = toWord 0 ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crWA = toWord (wB + (z + occ) * 0) ∧
      rd (semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
        .const crNp (toWord (nPos))]) s).M crNp = toWord (nPos) := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, crP, crWA, crNp]; (clear * - s nPos D z occ bX pL capW wB cap hs; omega))) only
      [rd_set_self, rd_set_ne]
    all_goals rfl
  have hH0 := hframe I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
    (by simp +decide only [Lo, Prim.dst, regs, crP, crWA, crNp, List.mem_cons, List.mem_nil_iff,
      forall_eq_or_imp, forall_eq, or_false, and_true])
  have hM0 := inv_sem I wf0 hM
  have hsz0 := size_sem I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s
  rw [projectedReadIR, semXIR_seq]
  generalize semXIR I (.blk [.const crP 0, .const crWA (toWord wB),
    .const crNp (toWord (nPos))]) s = s0 at r0 hH0 hM0 hsz0
  obtain ⟨p0, a0, n0⟩ := r0
  have hE : ∀ i, i ≠ crCp → i ≠ cTmp →
      rd (entryK crCp crNp (toWord (nPos)) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hcnt : rd (entryK crCp crNp (toWord (nPos)) s0.M) crCp = toWord (nPos) :=
    entryK_count hM0 (by decide) (by decide) (by decide) n0
  have hME := inv_entryK (c := crCp) (n := crNp) (K := toWord (nPos)) hM0 (by decide)
  have e : semXIR I (.loopK crCp crNp (toWord (nPos)) (projectedPos bX pL capW D z occ)) s0 =
      iterL (semXIR I (projectedPos bX pL capW D z occ)) crCp (nPos)
        ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩ := by
    simp only [semXIR, hcnt, toNat_toWord (show nPos < 2 ^ 64 by (clear * - hn; omega))]
  rw [e]
  have hy : ∀ y, regs ≤ y → y ≠ crCp ∧ y ≠ cTmp := fun y hy => by
    simp only [crCp, cTmp, regs] at *; (clear * - hy; omega)
  have hHE : ∀ y, regs ≤ y → rd (entryK crCp crNp (toWord (nPos)) s0.M) y = rd s.M y :=
    fun y hy' => by rw [hE y (hy y hy').1 (hy y hy').2, hH0 y hy']
  have e0 : (z + occ) * (0 + nPos) = (z + occ) * nPos := by rw [Nat.zero_add]
  obtain ⟨d1, d2, d3⟩ := projectedPos_loop hbX hbX2 hpL hlabels hD hX hcl hcw hn hD64 ho hcap hwB hwB2 (nPos) 0
    ⟨entryK crCp crNp (toWord (nPos)) s0.M, s0.o⟩
    (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - nPos; omega))) hME (by simp only [size_entryK]; (clear * - hsz hsz0; omega))
    (fun a ha => by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) (bX + a) = _
      rw [hHE _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega)), hXs a ha])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crP = _
      rw [hE _ (by decide) (by decide), p0])
    (by
      show rd (entryK crCp crNp (toWord (nPos)) s0.M) crWA = _
      rw [hE _ (by decide) (by decide), a0])
  rw [e0] at d2
  refine ⟨fun q hq t ht => d1 q (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))) (by (clear * - hq; omega)) t ht, fun y hy1 hy2 => ?_, d3⟩
  rw [d2 y hy1 (by (clear * - hy2; omega))]
  show rd (entryK crCp crNp (toWord (nPos)) s0.M) y = _
  rw [hHE y hy1]

end PosG

/-- **The column reads** of a tree of height `ht` with its cap at level `lv` (`2^ht` positions, `ht − lv` steps):
row word `t` of position `p` is `projectedRow ht lv z occ L cap p`'s word `t`; the index and the heap outside the rows
are kept. -/
theorem projectedReadIR_sem {bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hlabels : (L.map logicalAnswer).Nodup) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {ht' lv z occ capW wB : ℕ} {cap : List Digest} (hcl : ∀ q < 2 ^ ht', q / 2 ^ (ht' - lv) < cap.length)
    (hcw : capW + 4 * cap.length < 2 ^ 62) (hn : 2 ^ ht' < 2 ^ 62) (hD64 : ht' - lv < 64)
    (ho : occ < 2 ^ 60)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 =
        (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + (z + occ) * 2 ^ ht' ≤ bX) :
    (∀ p < 2 ^ ht', ∀ t < z + occ,
      rdK (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (wB + (z + occ) * p + t) = (projectedRow ht' lv z occ L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + (z + occ) * 2 ^ ht' ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M y =
        rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M
        (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (projectedReadIR bX pL capW wB (2 ^ ht') (ht' - lv) z occ) s₂).M := by
  obtain ⟨r1, r2, r3⟩ := idxIR4_sorted hbX hbX2 hpL c π L hs hq ht s hM hsz
  have hSX : Sorted4 pL (crTape c π L) L
      (fun a => rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a)) :=
    ⟨r1, r2, r3⟩
  obtain ⟨w1, w2, w3⟩ := projectedReadIR_sem4 hbX hbX2 hpL hlabels ⟨hs, hq, ht⟩ hSX s₂ hM₂ hX₂ hcl hcw hn hD64 ho hcap hwB
    hwB2 hsz₂
  refine ⟨fun p hp t ht'' => ?_, w2, fun a _ => w2 _ (by simp only [regs] at hbX ⊢; (clear * - hbX hbX2; omega))
    (.inr (by (clear * - hwB2; omega))), w3⟩
  rw [rdK, w1 p hp t ht'', projectedRow_word L cap hp ht'']

end Multiproof.TruncatedMerkle
