import SmallCapsDerive

/-!
# Derived words behind the openings

`SmallCapsDerive.walkFill` fills derived words in the first region of the front, in front of any
opening. The nine rounds after the last opening (the front from `tailLo` on) are filled here:
`tailFill` asks an untrusted advice for a round's bytes, writes them at the front offset of the raw
offset reached, and walks the round. As before nothing trusts the advice: `verifyFillT_log` shows
that an accepting run is an accepting run of the plain fast verifier on the final front.

The proof needs the fast walk, openings included, to be deterministic on a log and blind to the
front bytes it has not reached: `DetG`. A walk that stands at raw offset `off` has read front bytes
below `fpos off` only (`readFieldPos_fpos`); an opening reads its cap, which lies below the offset
reached (`CapsOK`), and the last opening reads the final polynomial, which ends in front of `tailLo`.
-/

set_option autoImplicit false
set_option maxRecDepth 24000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

/-- The front bytes a walk that stands at raw offset `off` can have read lie below this bound. -/
def fpos (off : Nat) : Nat :=
  if off ≤ 61944 then off
  else if off ≤ 114144 then 61944
  else if off ≤ 114784 then off - 52200
  else if off ≤ 147168 then 62584
  else if off ≤ 155720 then off - 84584
  else if off ≤ 176136 then 71136
  else off - 105000

theorem fpos_mono {a b : Nat} (h : a ≤ b) : fpos a ≤ fpos b := by
  unfold fpos
  split_ifs <;> omega

/-- Where a read lies in the front. -/
theorem readFieldPos_cases {n off w pos : Nat} (hp : readFieldPos n off w = some pos) :
    (off + w ≤ 61944 ∧ pos = off) ∨
    (114144 ≤ off ∧ off + w ≤ 114784 ∧ pos = 61944 + off - 114144) ∨
    (147168 ≤ off ∧ off + w ≤ 155720 ∧ pos = 62584 + off - 147168) ∨
    (176136 ≤ off ∧ off + w ≤ 176496 ∧ pos = 71136 + off - 176136) := by
  unfold readFieldPos at hp
  by_cases c0 : off + w ≤ 61944
  · have e0 : (0 ≤ off && off + w ≤ 61944) = true := by simp [c0]
    simp only [List.find?, e0] at hp
    split at hp
    · simp only [Option.some.injEq] at hp
      left; omega
    · cases hp
  · have e0 : (0 ≤ off && off + w ≤ 61944) = false := by simp [c0]
    by_cases c1 : 114144 ≤ off ∧ off + w ≤ 114784
    · have e1 : (114144 ≤ off && off + w ≤ 114784) = true := by simp [c1]
      simp only [List.find?, e0, e1] at hp
      split at hp
      · simp only [Option.some.injEq] at hp
        right; left; omega
      · cases hp
    · have e1 : (114144 ≤ off && off + w ≤ 114784) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      by_cases c2 : 147168 ≤ off ∧ off + w ≤ 155720
      · have e2 : (147168 ≤ off && off + w ≤ 155720) = true := by simp [c2]
        simp only [List.find?, e0, e1, e2] at hp
        split at hp
        · simp only [Option.some.injEq] at hp
          right; right; left; omega
        · cases hp
      · have e2 : (147168 ≤ off && off + w ≤ 155720) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        by_cases c3 : 176136 ≤ off ∧ off + w ≤ 176496
        · have e3 : (176136 ≤ off && off + w ≤ rawBytes) = true := by
            simp [rawBytes, c3.1, c3.2]
          simp only [List.find?, e0, e1, e2, e3] at hp
          split at hp
          · simp only [Option.some.injEq] at hp
            right; right; right; omega
          · cases hp
        · have e3 : (176136 ≤ off && off + w ≤ rawBytes) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases a : 176136 ≤ off
            · right
              exact decide_eq_false fun b => c3 ⟨a, b⟩
            · left
              exact decide_eq_false a
          simp only [List.find?, e0, e1, e2, e3] at hp
          cases hp

/-- A read ends below the bound of the offset behind it. -/
theorem readFieldPos_fpos {n off w pos : Nat} (hp : readFieldPos n off w = some pos) :
    pos + w ≤ fpos (off + w) := by
  have h := readFieldPos_cases hp
  unfold fpos
  split_ifs <;> omega

private theorem toList_extract' (x : ByteArray) (a b : Nat) :
    (x.extract a b).data.toList = (x.data.toList.take b).drop a := by
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take]

private theorem ext_list' {x y : ByteArray} (h : x.data.toList = y.data.toList) : x = y :=
  ByteArray.ext (Array.toList_inj.mp h)

/-- Fronts that agree below `B` have the same bytes there. -/
theorem get!_of_agree {f f' : ByteArray} {B : Nat}
    (h : ∀ x y, y ≤ B → f'.extract x y = f.extract x y) {i : Nat} (hi : i < B) :
    f'.get! i = f.get! i := by
  have e := congrArg (fun b : ByteArray => b.data.toList) (h 0 B (Nat.le_refl _))
  simp only [toList_extract', List.drop_zero] at e
  have g : f'.data.toList[i]? = f.data.toList[i]? := by
    have t := congrArg (fun l : List UInt8 => l[i]?) e
    simpa only [List.getElem?_take, if_pos hi] using t
  rcases f with ⟨d⟩
  rcases f' with ⟨d'⟩
  change d'[i]! = d[i]!
  rw [getElem!_def, getElem!_def, ← Array.getElem?_toList, ← Array.getElem?_toList]
  exact congrArg (fun o : Option UInt8 => o.getD default) g

theorem le64At_agree {f f' : ByteArray} {B o : Nat} (h : ∀ i < B, f'.get! i = f.get! i)
    (ho : o + 8 ≤ B) : L2Recover.le64At f' o = L2Recover.le64At f o := by
  unfold L2Recover.le64At
  rw [h o (by omega), h (o + 1) (by omega), h (o + 2) (by omega), h (o + 3) (by omega),
    h (o + 4) (by omega), h (o + 5) (by omega), h (o + 6) (by omega), h (o + 7) (by omega)]

/-- The context of the last level's row recovery reads the final polynomial, in front of `tailLo`. -/
theorem buildCtx_agree {f f' : ByteArray} (h : ∀ i < 71136, f'.get! i = f.get! i) (acc : List NV) :
    L2Recover.buildCtx f' acc = L2Recover.buildCtx f acc := by
  have e1 : (Array.ofFn fun j : Fin 516 => L2Recover.le64At f' (62872 + 16 * j.val)) =
      Array.ofFn fun j : Fin 516 => L2Recover.le64At f (62872 + 16 * j.val) := by
    congr 1
    funext j
    exact le64At_agree h (by have := j.isLt; omega)
  have e2 : (Array.ofFn fun j : Fin 516 => L2Recover.le64At f' (62880 + 16 * j.val)) =
      Array.ofFn fun j : Fin 516 => L2Recover.le64At f (62880 + 16 * j.val) := by
    congr 1
    funext j
    exact le64At_agree h (by have := j.isLt; omega)
  unfold L2Recover.buildCtx
  simp only [e1, e2]

theorem rowTailOf_agree {f f' : ByteArray} (acc : List NV) (i : Nat)
    (h : i = 2 → ∀ j < 71136, f'.get! j = f.get! j) : rowTailOf f' acc i = rowTailOf f acc i := by
  unfold rowTailOf
  by_cases h2 : i = 2
  · rw [if_pos h2, if_pos h2]
    simp only [buildCtx_agree (h h2) acc]
  · rw [if_neg h2, if_neg h2]

/-- A cap that ends at or below the offset reached is read in front of the bound. -/
theorem capHit_agree {f f' : ByteArray} {B : Nat} (hs : f'.size = f.size)
    (h : ∀ x y, y ≤ B → f'.extract x y = f.extract x y) (co ht lv p : Nat) (top : Digest)
    (hb : fpos (co + 32 * 2 ^ lv) ≤ B) : capHit f' co ht lv p top = capHit f co ht lv p top := by
  unfold capHit
  dsimp only
  split
  · rename_i hloc
    rw [readField_eq_pos, readField_eq_pos, hs]
    cases hp : readFieldPos f.size (co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))) 32 with
    | none => rfl
    | some pos =>
      have b := readFieldPos_fpos hp
      have m : co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv)) + 32 ≤ co + 32 * 2 ^ lv := by
        generalize 2 ^ lv = c at hloc ⊢
        omega
      have le : pos + 32 ≤ B := Nat.le_trans b (Nat.le_trans (fpos_mono m) hb)
      simp only [Option.map, h pos (pos + 32) le]
  · rfl

/-! ## The fast walk, openings included -/

/-- The caps read so far end at or below the offset reached. -/
def CapsOK (levs : List Lev) (s : DriverFast) : Prop :=
  ∀ c ∈ s.caps, c.1 + 32 * 2 ^ capOfL levs c.2.1 c.2.2 ≤ s.off

/-- A step of the fast driver, as a function of the front, that reaches one state on a log whatever
its continuation, appends the rows it opens to the view, and reaches the same state on any front
that agrees below the bound of the offset reached. -/
def DetG (levs : List Lev) (f : ByteArray) (a : ByteArray → StepFast) : Prop :=
  ∀ (s : DriverFast) (k0 : DriverFast → OProg Bool) (log : Log), CapsOK levs s →
    (a f s k0).runLog log = some true →
    ∃ (s' : DriverFast) (rows : ByteArray), s.off ≤ s'.off ∧ s'.view = s.view ++ rows ∧
      CapsOK levs s' ∧
      (∀ k : DriverFast → OProg Bool, (a f s k).runLog log = (k s').runLog log) ∧
      (∀ (f' : ByteArray) (hi : Nat) (v' : ByteArray), s'.off ≤ hi → f'.size = f.size →
        (∀ x y, y ≤ fpos hi → f'.extract x y = f.extract x y) → v'.size = s.view.size →
        ∀ k : DriverFast → OProg Bool,
          (a f' {s with view := v'} k).runLog log = (k {s' with view := v' ++ rows}).runLog log)

theorem append_empty' (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ByteArray.ext
  simp

section DetG
variable (f : ByteArray) (levs : List Lev)

theorem detG_skip : DetG levs f (fun g => (primitivesFast g levs).skip) :=
  fun s _ _ hc _ => ⟨s, ByteArray.empty, Nat.le_refl _, (append_empty' _).symm, hc, fun _ => rfl,
    fun _ _ v' _ _ _ _ k => by rw [append_empty']; rfl⟩

theorem detG_seq {a b : ByteArray → StepFast} (ha : DetG levs f a) (hb : DetG levs f b) :
    DetG levs f (fun g => (primitivesFast g levs).seq (a g) (b g)) := by
  intro s k0 log hc h
  obtain ⟨s1, r1, o1, v1, c1, e1, g1⟩ := ha s (fun s' => b f s' k0) log hc h
  have h2 : (b f s1 k0).runLog log = some true := (e1 (fun s' => b f s' k0)).symm.trans h
  obtain ⟨s2, r2, o2, v2, c2, e2, g2⟩ := hb s1 k0 log c1 h2
  refine ⟨s2, r1 ++ r2, Nat.le_trans o1 o2, ?_, c2, fun k => ?_, fun f' hi v' hhi hs hx hv k => ?_⟩
  · rw [v2, v1, ByteArray.append_assoc]
  · exact (e1 (fun s' => b f s' k)).trans (e2 k)
  · have step1 := g1 f' hi v' (Nat.le_trans o2 hhi) hs hx hv (fun t => b f' t k)
    have hv2 : (v' ++ r1).size = s1.view.size := by
      rw [v1, ByteArray.size_append, ByteArray.size_append, hv]
    have step2 := g2 f' hi (v' ++ r1) hhi hs hx hv2 k
    rw [← ByteArray.append_assoc]
    exact step1.trans step2

theorem detG_rd (w : Nat) : DetG levs f (fun g => (primitivesFast g levs).rd w) := by
  intro s k0 log hc h
  cases hp : readFieldPos f.size s.off w with
  | none => simp [primitivesFast, hp, OProg.runLog] at h
  | some pos =>
    refine ⟨{ s with
        off := s.off + w
        nr := s.nr + 1
        buf := pushSlice f pos w s.buf
        fastAcc := .rd pos w :: s.fastAcc }, ByteArray.empty, Nat.le_add_right _ _,
      (append_empty' _).symm, fun c hm => Nat.le_trans (hc c hm) (Nat.le_add_right _ _),
      fun k => ?_, fun f' hi v' hhi hs hx hv k => ?_⟩
    · simp only [primitivesFast, hp]
    · have hp' : readFieldPos f'.size s.off w = some pos := by rw [hs]; exact hp
      have b : pos + w ≤ fpos hi := Nat.le_trans (readFieldPos_fpos hp) (fpos_mono hhi)
      simp only [primitivesFast, hp']
      rw [pushSlice_eq, pushSlice_eq, hx pos (pos + w) b, append_empty']

theorem detG_cap (ht w : Nat) : DetG levs f (fun g => (primitivesFast g levs).cap ht w) := by
  intro s k0 log hc h
  cases hp : readFieldPos f.size s.off (32 * 2 ^ capOfL levs ht w) with
  | none => simp [primitivesFast, hp, OProg.runLog] at h
  | some pos =>
    refine ⟨{ s with
        off := s.off + 32 * 2 ^ capOfL levs ht w
        buf := pushSlice f pos (32 * 2 ^ capOfL levs ht w) s.buf
        caps := s.caps ++ [(s.off, ht, w)]
        fastAcc := .cap ht w :: s.fastAcc }, ByteArray.empty, Nat.le_add_right _ _,
      (append_empty' _).symm, fun c hm => ?_, fun k => ?_, fun f' hi v' hhi hs hx hv k => ?_⟩
    · rcases List.mem_append.mp hm with old | new
      · exact Nat.le_trans (hc c old) (Nat.le_add_right _ _)
      · rw [List.mem_singleton.mp new]
    · simp only [primitivesFast, hp]
    · have hp' : readFieldPos f'.size s.off (32 * 2 ^ capOfL levs ht w) = some pos := by
        rw [hs]; exact hp
      have b : pos + 32 * 2 ^ capOfL levs ht w ≤ fpos hi :=
        Nat.le_trans (readFieldPos_fpos hp) (fpos_mono hhi)
      simp only [primitivesFast, hp']
      rw [pushSlice_eq, pushSlice_eq, hx pos (pos + 32 * 2 ^ capOfL levs ht w) b, append_empty']

theorem detG_reset : DetG levs f (fun g => (primitivesFast g levs).reset) :=
  fun s _ _ hc _ => ⟨{ s with ps := [] }, ByteArray.empty, Nat.le_refl _, (append_empty' _).symm, hc,
    fun _ => rfl, fun _ _ v' _ _ _ _ k => by rw [append_empty']; rfl⟩

theorem detG_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    DetG levs f (fun g => (primitivesFast g levs).draw chk upd) := by
  intro s k0 log hc h
  simp only [primitivesFast] at h
  by_cases fit : 32 + s.buf.size ≤ queryCap
  · rw [if_pos fit, log_query] at h
    cases hd : logDigest log (digestBytes s.st ++ s.buf) with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind] at h
      by_cases good : chk (answerBits d) = true
      · refine ⟨{ s with
            st := d
            buf := ByteArray.empty
            ps := upd s.ps (answerBits d)
            fastAcc := .draw d :: s.fastAcc }, ByteArray.empty, Nat.le_refl _,
          (append_empty' _).symm, hc, fun k => ?_, fun f' hi v' _ _ _ _ k => ?_⟩
        · simp only [primitivesFast, if_pos fit, log_query, hd, Option.bind, if_pos good]
        · simp only [primitivesFast, if_pos fit, log_query, hd, Option.bind, if_pos good]
          rw [append_empty']
      · simp [if_neg good, OProg.runLog] at h
  · simp [if_neg fit, OProg.runLog] at h

theorem detG_rep {a : ByteArray → StepFast} (ha : DetG levs f a) :
    ∀ n, DetG levs f (fun g => (primitivesFast g levs).rep (a g) n)
  | 0 => detG_skip f levs
  | n + 1 => detG_seq f levs ha (detG_rep ha n)

theorem detG_posRest (ht : Nat) : ∀ cs, DetG levs f (fun g => (primitivesFast g levs).posRest ht cs)
  | [] => detG_skip f levs
  | c :: cs => detG_seq f levs (detG_draw f levs tt (addPs ht c)) (detG_posRest ht cs)

theorem detG_opn (i : Nat) : DetG levs f (fun g => (primitivesFast g levs).opn i) := by
  intro s k0 log hc h
  simp only [primitivesFast] at h
  cases hcap : s.caps[i]? with
  | none => simp [hcap, OProg.runLog] at h
  | some cap =>
    obtain ⟨co, ht, wd⟩ := cap
    cases hf : frames[i]? with
    | none => simp [hcap, hf, OProg.runLog] at h
    | some fr =>
      simp only [hcap, hf] at h
      split at h
      · simp [OProg.runLog] at h
      · rename_i hcond
        rw [RecursionFast.Multiproof.runLog_bind] at h
        generalize hR : (openCompressed _ _ _ _ _ _ _).runLog log = R at h
        cases R with
        | none => simp at h
        | some result =>
          cases result with
          | none => simp [OProg.runLog] at h
          | some batch =>
            obtain ⟨opened, next⟩ := batch
            simp only [Option.bind] at h
            split at h
            · rename_i hall
              split at h
              · simp [OProg.runLog] at h
              · rename_i hsz
                have capIn : (co, ht, wd) ∈ s.caps := List.mem_of_getElem? hcap
                have capLe := hc _ capIn
                refine ⟨{ s with
                    off := s.off + opened.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd))
                    fastAcc := .rows i s.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd)
                      ((List.range s.ps.length).map fun row =>
                        s.view.size + row * (8 * min (occL levs ht wd) wd)) :: s.fastAcc
                    read := next
                    openSizes := s.openSizes.push
                      (opened.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)))
                    view := pushRows s.view opened }, concatRows opened, Nat.le_add_right _ _,
                  pushRows_eq _ _, fun c hm => Nat.le_trans (hc c hm) (Nat.le_add_right _ _),
                  fun k => ?_, fun f' hi v' hhi hs hx hv k => ?_⟩
                · simp only [primitivesFast, hcap, hf]
                  rw [if_neg hcond, RecursionFast.Multiproof.runLog_bind, hR]
                  simp only [Option.bind]
                  rw [if_pos hall, if_neg hsz]
                · have ct : ∀ (p : Nat) (top : Digest),
                      capHit f' co ht (capOfL levs ht wd) p top = capHit f co ht (capOfL levs ht wd) p top :=
                    fun p top => capHit_agree hs hx co ht _ p top
                      (fpos_mono (Nat.le_trans capLe (Nat.le_trans (Nat.le_add_right _ _) hhi)))
                  have rt : rowTailOf f' s.fastAcc i = rowTailOf f s.fastAcc i := by
                    apply rowTailOf_agree
                    intro i2 j hj
                    subst i2
                    have hfr : fr = ⟨8552, 155720, 20416, 62584⟩ := by
                      have t := hf
                      simp [frames] at t
                      exact t.symm
                    subst hfr
                    have st : s.off = 155720 := by
                      by_contra ne
                      exact hcond (Or.inr (Or.inl ne))
                    have sz : opened.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) = 20416 := by
                      by_contra ne
                      exact hsz (Or.inl ne)
                    have reach : 176136 ≤ hi := by
                      have t := hhi
                      simp only [sz, st] at t
                      omega
                    have bound : 71136 ≤ fpos hi := by
                      have t := fpos_mono reach
                      have e : fpos 176136 = 71136 := by decide
                      omega
                    exact get!_of_agree (fun x y hy => hx x y (Nat.le_trans hy bound)) hj
                  simp only [primitivesFast, hcap, hf]
                  rw [if_neg hcond, rt, RecursionFast.Multiproof.runLog_bind, hR]
                  simp only [Option.bind, ct]
                  rw [if_pos hall, if_neg hsz, pushRows_eq, hv]
            · simp [OProg.runLog] at h

theorem detG_item : ∀ it : Lvm6.V.Item, DetG levs f (fun g => (primitivesFast g levs).item levs it)
  | .E k => detG_rep f levs (detG_rd f levs 16) k
  | .K k => detG_rep f levs (detG_rd f levs 8) k
  | .cap _ => detG_cap f levs _ _
  | .G g => detG_seq f levs (detG_rd f levs 8) (detG_draw f levs (pw g) keepPs)
  | .D k => detG_rep f levs (detG_draw f levs tt keepPs) k
  | .B => detG_draw f levs tt keepPs
  | .pos _ _ => detG_seq f levs (detG_reset f levs) (detG_seq f levs (detG_rd f levs 8)
      (detG_seq f levs (detG_draw f levs _ _) (detG_posRest f levs _ _)))
  | .open i => detG_opn f levs i

theorem detG_walk : ∀ seg : List Lvm6.V.Item, DetG levs f (fun g => (primitivesFast g levs).walk levs seg)
  | [] => detG_skip f levs
  | it :: r => detG_seq f levs (detG_item f levs it) (detG_walk r)

end DetG

/-! ## Writing behind the openings -/

theorem putAt_size (f : ByteArray) (o : Nat) (d : ByteArray) : (putAt f o d).size = f.size := by
  rw [putAt_eq]
  split
  · simp only [ByteArray.size_append, ByteArray.size_extract]
    omega
  · rfl

/-- `putAt` changes nothing below its offset. -/
theorem putAt_below (f : ByteArray) (o : Nat) (d : ByteArray) :
    ∀ a b, b ≤ o → (putAt f o d).extract a b = f.extract a b := by
  intro a b hb
  rw [putAt_eq]
  split
  · rename_i hfit
    have hl : f.data.toList.length = f.size := Array.length_toList
    have lst : (f.extract 0 o ++ d ++ f.extract (o + d.size) f.size).data.toList =
        f.data.toList.take o ++ d.data.toList ++ f.data.toList.drop (o + d.size) := by
      simp only [ByteArray.data_append, Array.toList_append, toList_extract', List.drop_zero]
      rw [← hl, List.take_length]
    apply ext_list'
    rw [toList_extract', toList_extract', lst, List.append_assoc,
      List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
      Nat.min_eq_left hb]
  · rfl

/-- A write inside the front commutes with appending the opened rows. -/
theorem putAt_append (f r : ByteArray) (o : Nat) (d : ByteArray) (h : o + d.size ≤ f.size) :
    putAt (f ++ r) o d = putAt f o d ++ r := by
  have hl : f.data.toList.length = f.size := Array.length_toList
  have hr : r.data.toList.length = r.size := Array.length_toList
  rw [putAt_eq, putAt_eq, if_pos h, if_pos (by rw [ByteArray.size_append]; omega)]
  apply ext_list'
  simp only [ByteArray.data_append, Array.toList_append, toList_extract', List.drop_zero,
    ByteArray.size_append]
  rw [List.take_append_of_le_length (by omega),
    List.take_of_length_le (l := f.data.toList ++ r.data.toList) (by rw [List.length_append]; omega),
    List.drop_append_of_le_length (by omega), ← hl, List.take_length, List.append_assoc,
    List.append_assoc, List.append_assoc]

/-- The raw offset of the tail. -/
def tailRaw : Nat := 176136

/-- A raw offset of the tail minus its front offset. -/
def tailShift : Nat := 105000

/-- In front of each segment, write the advice's bytes at the front offset of the raw offset
reached, in the front and in the view, then walk the segment. The walk rejects a write that does
not lie from `tailLo` on; an empty answer writes nothing. -/
def tailFill {τ : Type} (levs : List Lev) (adv : τ → ByteArray → List NV → τ × ByteArray) :
    List (List Lvm6.V.Item) → τ → ByteArray → DriverFast →
      (ByteArray → DriverFast → OProg Bool) → OProg Bool
  | [], _, front, s, k => k front s
  | seg :: more, st, front, s, k =>
    let r := adv st s.view s.fastAcc
    if tailRaw ≤ s.off ∧ s.off - tailShift + r.2.size ≤ front.size then
      let filled := putAt front (s.off - tailShift) r.2
      (primitivesFast filled levs).walk levs seg { s with view := putAt s.view (s.off - tailShift) r.2 }
        fun s' => tailFill levs adv more r.1 filled s' k
    else .ret false

theorem tailFill_log {τ : Type} (levs : List Lev) (adv : τ → ByteArray → List NV → τ × ByteArray)
    (K : ByteArray → DriverFast → OProg Bool) (log : Log) :
    ∀ (segs : List (List Lvm6.V.Item)) (st : τ) (front : ByteArray) (s : DriverFast) (rows : ByteArray),
      s.view = front ++ rows → CapsOK levs s →
      (tailFill levs adv segs st front s K).runLog log = some true →
      ∃ ff, ff.size = front.size ∧ (∀ a b, b ≤ tailLo → ff.extract a b = front.extract a b) ∧
        (∀ a b, b ≤ fpos s.off → ff.extract a b = front.extract a b) ∧
        ((primitivesFast ff levs).walk levs segs.flatten { s with view := ff ++ rows } (K ff)).runLog log =
          some true
  | [], _, front, s, rows, hv, _, h => by
    refine ⟨front, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    rw [← hv]
    exact h
  | seg :: more, st, front, s, rows, hv, hc, h => by
    simp only [tailFill] at h
    generalize adv st s.view s.fastAcc = r at h
    split at h
    · rename_i hg
      have fit : s.off - tailShift + r.2.size ≤ front.size := hg.2
      have hview : putAt s.view (s.off - tailShift) r.2 = putAt front (s.off - tailShift) r.2 ++ rows := by
        rw [hv]
        exact putAt_append _ _ _ _ fit
      have hcs : CapsOK levs { s with view := putAt s.view (s.off - tailShift) r.2 } := hc
      obtain ⟨s1, r1, o1, v1, c1, e1, g1⟩ :=
        detG_walk (putAt front (s.off - tailShift) r.2) levs seg _ _ log hcs h
      have h' := (e1 _).symm.trans h
      have hv1 : s1.view = putAt front (s.off - tailShift) r.2 ++ (rows ++ r1) := by
        rw [v1]
        show putAt s.view (s.off - tailShift) r.2 ++ r1 = _
        rw [hview, ByteArray.append_assoc]
      obtain ⟨ff, sz, lowT, lowP, run⟩ :=
        tailFill_log levs adv K log more r.1 _ s1 (rows ++ r1) hv1 c1 h'
      have szF := putAt_size front (s.off - tailShift) r.2
      have below := putAt_below front (s.off - tailShift) r.2
      have posT : tailLo ≤ s.off - tailShift := by
        have t := hg.1
        unfold tailRaw at t
        unfold tailLo tailShift
        omega
      have posP : fpos s.off ≤ s.off - tailShift := by
        have t := hg.1
        unfold tailRaw at t
        unfold fpos tailShift
        split_ifs <;> omega
      have o1' : s.off ≤ s1.off := o1
      refine ⟨ff, sz.trans szF, fun a b hb => (lowT a b hb).trans (below a b (Nat.le_trans hb posT)),
        fun a b hb => (lowP a b (Nat.le_trans hb (fpos_mono o1'))).trans
          (below a b (Nat.le_trans hb posP)), ?_⟩
      rw [List.flatten_cons, walkFast_append]
      have hsz : (ff ++ rows).size = (putAt s.view (s.off - tailShift) r.2).size := by
        rw [hview, ByteArray.size_append, ByteArray.size_append, sz]
      have step := g1 ff s1.off (ff ++ rows) (Nat.le_refl _) sz lowP hsz
        (fun t => (primitivesFast ff levs).walk levs more.flatten t (K ff))
      rw [ByteArray.append_assoc] at step
      exact step.trans run
    · simp [OProg.runLog] at h

theorem headD_tail_flatten {α : Type} (l : List (List α)) :
    l.headD [] ++ l.tail.flatten = l.flatten := by
  cases l <;> simp

/-- A schedule cut twice: the leading segments, the segment up to the tail, the tail's segments and
the rest. -/
theorem sched_split (s : List Lvm6.V.Item) (lens lensT : List Nat) :
    s = (splitLens lens s).1.flatten ++
      ((splitLens lensT (splitLens lens s).2).1.headD [] ++
        ((splitLens lensT (splitLens lens s).2).1.tail.flatten ++
          (splitLens lensT (splitLens lens s).2).2)) := by
  have e1 := splitLens_flatten lens s
  have e2 := splitLens_flatten lensT (splitLens lens s).2
  have e3 := headD_tail_flatten (splitLens lensT (splitLens lens s).2).1
  have inner : (splitLens lensT (splitLens lens s).2).1.headD [] ++
      ((splitLens lensT (splitLens lens s).2).1.tail.flatten ++
        (splitLens lensT (splitLens lens s).2).2) = (splitLens lens s).2 := by
    rw [← List.append_assoc, e3, e2]
  rw [inner]
  exact e1.symm

/-! ## The verifier that fills in front of and behind the openings -/

/-- `verifyFill`, then the segment up to the tail (the openings are in it), then `tailFill` on the
segments cut by `lensT` after it, then the rest of the schedule. -/
def verifyFillT {σ τ : Type} (shape : VShape) (lens lensT : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (advT : τ → ByteArray → List NV → τ × ByteArray) (t0 : τ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) : OProg Bool :=
  if front0.size = frontBytes then
    let header := front0.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          walkFill shape.levs adv (splitLens lens shape.sched).1 st0 front0
            ⟨hdrLen shape, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], front0, []⟩
            fun front s =>
              (primitivesFast front shape.levs).walk shape.levs
                ((splitLens lensT (splitLens lens shape.sched).2).1.headD []) s fun s2 =>
                  tailFill shape.levs advT (splitLens lensT (splitLens lens shape.sched).2).1.tail t0
                    front s2 fun ff s3 =>
                      (primitivesFast ff shape.levs).walk shape.levs
                        (splitLens lensT (splitLens lens shape.sched).2).2 s3 (finishFast F)
    else .ret false
  else .ret false

theorem verifyFillT_log {σ τ : Type} (shape : VShape) (hh : hdrLen shape ≤ tailLo)
    (lens lensT : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (advT : τ → ByteArray → List NV → τ × ByteArray) (t0 : τ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) (log : Log)
    (h : (verifyFillT shape lens lensT adv st0 advT t0 F vk c front0 payload).runLog log = some true) :
    ∃ ff, ff.size = front0.size ∧
      (∀ a b, b ≤ max (hdrLen shape) fillLo → ff.extract a b = front0.extract a b) ∧
      (∀ a b, fillHi ≤ a → b ≤ tailLo → ff.extract a b = front0.extract a b) ∧
      (verifyWithFast shape F vk c ff payload).runLog log = some true := by
  unfold verifyFillT at h
  by_cases hsize : front0.size = frontBytes
  · rw [if_pos hsize] at h
    dsimp only at h
    split at h
    · rename_i hok
      rw [log_query] at h
      cases ha : logDigest log q0Q with
      | none => simp [ha] at h
      | some a₀ =>
        simp only [ha, Option.bind] at h
        rw [log_query] at h
        cases hs : logDigest log (digestBytes a₀ ++ front0.extract 0 (hdrLen shape)) with
        | none => simp [hs] at h
        | some st =>
          simp only [hs, Option.bind] at h
          have key := sched_split shape.sched lens lensT
          generalize (splitLens lens shape.sched).1 = segs1 at h key
          generalize (splitLens lensT (splitLens lens shape.sched).2).1 = cut at h key
          generalize (splitLens lensT (splitLens lens shape.sched).2).2 = cutRest at h key
          obtain ⟨ff1, ok, run1⟩ := walkFill_log shape.levs adv _ log segs1 st0 front0 _ rfl h
          rw [← walkFast_append] at run1
          have caps0 : CapsOK shape.levs
              ({ off := hdrLen shape, buf := ByteArray.empty, st := st, caps := [], ps := [], nr := 0,
                 read := ⟨payload, 0, none⟩, openSizes := #[], view := ff1, fastAcc := [] } : DriverFast) := by
            intro cp hm
            cases hm
          obtain ⟨s2, rows, -, v2, c2, e2, g2⟩ :=
            detG_walk ff1 shape.levs (segs1.flatten ++ cut.headD []) _ _ log caps0 run1
          have h2 := (e2 _).symm.trans run1
          obtain ⟨ff, sz, lowT, lowP, run⟩ :=
            tailFill_log shape.levs advT _ log cut.tail t0 ff1 s2 rows v2 c2 h2
          rw [← walkFast_append] at run
          have step := g2 ff s2.off ff (Nat.le_refl _) sz lowP sz
            (fun t => (primitivesFast ff shape.levs).walk shape.levs (cut.tail.flatten ++ cutRest) t
              (finishFast F))
          have total := step.trans run
          dsimp only at total
          rw [← walkFast_append, List.append_assoc, ← key] at total
          have fl : fillLo ≤ tailLo := by decide
          refine ⟨ff, sz.trans ok.1,
            fun a b hb => (lowT a b (Nat.le_trans hb (Nat.max_le.mpr ⟨hh, fl⟩))).trans (ok.2.1 a b hb),
            fun a b ha hb => (lowT a b hb).trans (ok.2.2 a b ha), ?_⟩
          have hdr : ff.extract 0 (hdrLen shape) = front0.extract 0 (hdrLen shape) :=
            (lowT _ _ hh).trans (ok.2.1 _ _ (Nat.le_max_left _ _))
          unfold verifyWithFast
          rw [if_pos ((sz.trans ok.1).trans hsize)]
          dsimp only
          rw [hdr, if_pos hok, log_query, ha]
          simp only [Option.bind]
          rw [log_query, hs]
          simp only [Option.bind]
          exact total
    · simp [OProg.runLog] at h
  · rw [if_neg hsize] at h
    simp [OProg.runLog] at h

/-! ## Query cost -/

theorem tailFill_cost {τ : Type} (levs : List Lev) (adv : τ → ByteArray → List NV → τ × ByteArray)
    (H : ByteArray → Digest) (b : Nat) (K : ByteArray → DriverFast → OProg Bool)
    (hK : ∀ ff t, ((K ff t).queries H).length ≤ b) :
    ∀ (segs : List (List Lvm6.V.Item)) (st : τ) (front : ByteArray) (s : DriverFast),
      ((tailFill levs adv segs st front s K).queries H).length ≤ queryCosts.walk levs segs.flatten + b
  | [], _, front, s => by
    have := hK front s
    simpa only [tailFill, List.flatten_nil, Prims.walk, queryCosts, Nat.zero_add] using this
  | seg :: more, st, front, s => by
    simp only [tailFill]
    split
    · rw [List.flatten_cons, queryCosts_append, Nat.add_assoc]
      exact walk_withinF _ levs seg H _ _ (fun s' => tailFill_cost levs adv H b K hK more _ _ _) _
    · simp [OProg.queries]

theorem verifyFillT_cost {σ τ : Type} (shape : VShape) (lens lensT : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (advT : τ → ByteArray → List NV → τ × ByteArray) (t0 : τ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) (H : ByteArray → Digest) :
    ((verifyFillT shape lens lensT adv st0 advT t0 F vk c front0 payload).queries H).length ≤
      queryCosts.walk shape.levs shape.sched + 2 := by
  have key := sched_split shape.sched lens lensT
  have cost := congrArg (queryCosts.walk shape.levs) key
  rw [queryCosts_append, queryCosts_append, queryCosts_append] at cost
  unfold verifyFillT
  split
  · dsimp only
    split
    · simp only [OProg.queries, List.length_cons]
      refine Nat.add_le_add_right ?_ 2
      rw [cost]
      have restK : ∀ (ff : ByteArray) (t : DriverFast),
          (((primitivesFast ff shape.levs).walk shape.levs
            (splitLens lensT (splitLens lens shape.sched).2).2 t (finishFast F)).queries H).length ≤
            queryCosts.walk shape.levs (splitLens lensT (splitLens lens shape.sched).2).2 := fun ff t => by
        simpa only [Nat.add_zero] using walk_withinF ff shape.levs _ H 0 (finishFast F)
          (finishFast_cost F H) t
      exact walkFill_cost shape.levs adv H _ _
        (fun ff t => walk_withinF ff shape.levs _ H _ _
          (fun s2 => tailFill_cost shape.levs advT H _ _ restK _ _ _ _) t)
        (splitLens lens shape.sched).1 st0 front0 _
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## From the fast run to the specified verifier, with the checkpoint -/

open Lvm6 Lvm6.X Lvm.X in
/-- **An accepting run of the verifier that fills**: some front, equal to the expanded one outside
`[fillLo, fillHi)` and below `tailLo`, restores a raw proof that the specified verifier accepts on
the same log, and the checkpoint is the first-match chain's answer at position `ckChain`. -/
theorem verifyFillT_sound {σ τ : Type} (lens lensT : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (advT : τ → ByteArray → List NV → τ × ByteArray) (t0 : τ)
    (F : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen (toV P17)) F)
    (ck vk c : Digest) (front0 payload : Proof) (log : Log)
    (h : (verifyFillT (toV P17) lens lensT adv st0 advT t0 (Fck ck F) vk c front0 payload).runLog log =
      some true) :
    ∃ ff raw opened, Filled front0 ff ∧ Restored ff raw opened ∧
      (VS6 (toV P17) F vk c raw).runLog log = some true ∧
      fmAns (fsQ6 P17 raw) zeroDL log ckChain = some ck := by
  have hhdr : hdrLen (toV P17) ≤ 61944 := by decide
  have hht : hdrLen (toV P17) ≤ tailLo := by decide
  obtain ⟨ff, sz, low, mid, hFck⟩ :=
    verifyFillT_log (toV P17) hht lens lensT adv st0 advT t0 (Fck ck F) vk c front0 payload log h
  have hF := verifyWithFast_mono (toV P17) (Fck ck F) F
    (fun π acc hh => (Bool.and_eq_true_iff.mp hh).1) vk c ff payload log hFck
  obtain ⟨raw, opened, run⟩ := fast_to_spec (toV P17) hhdr F hExt vk c ff payload log hF
  obtain ⟨raw', opened', run'⟩ := fast_to_spec (toV P17) hhdr (Fck ck F)
    (Fck_valExt _ ck F hExt) vk c ff payload log hFck
  have restored := verifyWith_restored run
  have restored' := verifyWith_restored run'
  have accepts := verifyWith_replays (toV P17) F hhdr vk c ff payload log raw opened run
  have accepts' := verifyWith_replays (toV P17) (Fck ck F) hhdr vk c ff payload log raw' opened' run'
  obtain ⟨acc, hacc, _, hdraws⟩ := Lvm6.DriverChain.driver_chain_of P17 Lvm6.DriverChain.walkOK_P17
    (Fck ck F) vk c raw' log accepts'
  have hck := of_decide_eq_true (Bool.and_eq_true_iff.mp hacc).2
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hck
  have chain' : fmAns (fsQ6 P17 raw') zeroDL log ckChain = some ck := by
    have := hdraws (ckChain - 2) hlt
    rw [hget] at this
    exact this
  refine ⟨ff, raw, opened, ⟨sz, fun a b hb => low a b (Nat.le_trans hb (Nat.le_max_right _ _)), mid⟩,
    restored, accepts, ?_⟩
  rw [← chain']
  refine fmAns_congr zeroDL log ckChain fun p hp a => ?_
  unfold fsQ6
  split
  · rfl
  · have low' := msg_low hp
    have e1 := field_restored_at restored (i := 0) (start := 0) (stop := 61944) (dest := 0)
      (off := (msg6 P17 p).1) (len := (msg6 P17 p).2) (by simp [fieldSites]) (Nat.zero_le _) low'
    have e2 := field_restored_at restored' (i := 0) (start := 0) (stop := 61944) (dest := 0)
      (off := (msg6 P17 p).1) (len := (msg6 P17 p).2) (by simp [fieldSites]) (Nat.zero_le _) low'
    rw [e1, e2]

end Multiproof.SmallCaps
