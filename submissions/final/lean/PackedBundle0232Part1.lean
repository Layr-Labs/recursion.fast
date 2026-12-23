import PackedBundle0231Part1
import PackedBundle0209
import PackedBundle0224
import PackedBundle0200
import PackedBundle0191
import PackedBundle0212
import Lvm6TyStmt
import PackedBundle0205
import Lvm6WhirProg

section ScopeLvm6VPhiBK
-- New for lvm6 (WP-PHIV6): the `BITS` kind of `Φ_Q`'s class evaluator. NODE3's F2 lays every row of a `BITS` class
-- (`LvmQTypedBits.chunkRows`, `Lvm6NodeBits.rowBlk6`) as one instance of an auxiliary class: `2^β` booleanity rows
-- (bit word `z` at slot `z`, matrices `bo`) and the word row (slot `iw`, matrix `ow`, bit `z` with coefficient
-- `g^z`) over the instance's first `nb ≤ 2^β` words (`BITS`: `nb = 64`; PoW: `nb = 64 − g`). Their template sum has a closed form in `O(β)` products, so the kind
-- costs `O(β + L)` products a class, none an instance; the outputs and cells stay a class (`CTpl`) and externals.


/-!
# The `BITS` kind

* **`BKB`**: a class geometry (`xb`, `a`, `yb`, `bb`, `n`, `L`) and the bit template's parameters (`β`, `nb`, `bo`,
  `iw`, `ow`, `g`); **`BKB.tpl`** (the template entries), **`BKB.toCTpl`** (the same as a class with only these
  entries), **`BKB.ents`**, **`BKB.okB`** (`toCTpl`'s check, `β ≤ a`, `β ≤ bb`).
* `gpw` (powers by multiplication), **`powPre`**, **`powPre_eq`**: `Σ_{z<e} g^z·eq(r, z)` by the bits of `e`.
* **`BKB.V0`**: the template's sum on the low tables in closed form (`wPreH` for the booleanity rows, `powPre` for the
  word row), **`BKB.V0_eq`**.
* **`BKB.valW`** (`clsCombF` with `V0`, no previous-instance or fixed-word sums), **`BKB.valW_eq`**: the sum of the
  entries' `qv`.
-/

set_option autoImplicit false

namespace Lvm6.V

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- `g^z` by repeated multiplication. -/
def gpw (g : FE2) : ℕ → FE2
  | 0 => 1
  | z + 1 => gpw g z * g

theorem gpw_add (g : FE2) (u : ℕ) : ∀ v, gpw g (u + v) = gpw g u * gpw g v
  | 0 => by simp [gpw]
  | v + 1 => by rw [← Nat.add_assoc, gpw, gpw, gpw_add g u v, mul_assoc]

theorem gpw_sq (g : FE2) : ∀ u, gpw g (2 * u) = gpw (g * g) u
  | 0 => rfl
  | u + 1 => by
    rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring, gpw, gpw, gpw, gpw_sq g u, mul_assoc]

/-- **A `BITS` kind**: a class geometry and its bit template's parameters. -/
structure BKB where
  xb : ℕ
  a : ℕ
  yb : ℕ
  bb : ℕ
  n : ℕ
  L : ℕ
  β : ℕ
  nb : ℕ
  bo : List ℕ
  iw : ℕ
  ow : ℕ
  g : FE2
  deriving Inhabited

/-- **The bit template**: booleanity entries `(1, o, z, z)` (`o ∈ bo`, `z < nb`) and the word row
`(g^z, ow, iw, z)`. -/
def BKB.tpl (k : BKB) : List Q4 :=
  (k.bo.flatMap fun o => (List.range k.nb).map fun z => ((1 : FE2), o, z, z)) ++
    (List.range k.nb).map fun z => (gpw k.g z, k.ow, k.iw, z)

/-- A cover of singles only. -/
def sglCov (t : List Q4) : RCov := ⟨⟨#[], #[], #[], #[], (t.map fun e => (⟨e.2.1, e.2.2.1, e.1, e.2.2.2⟩ : CSgl)).toArray⟩, #[]⟩

theorem sglCov_ents (t : List Q4) : (sglCov t).ents = t := by
  have h0 : ∀ (β : ℕ) (sl ce : Array ℕ), (default : FBk).ents β sl ce = [] := fun _ _ _ => rfl
  simp [sglCov, RCov.ents, FCov.ents, h0, Function.comp_def]

/-- The kind as a class with only its template's entries. -/
def BKB.toCTpl (k : BKB) : CTpl := ⟨k.xb, k.a, k.yb, k.bb, k.n, k.L, sglCov k.tpl, sglCov [], sglCov []⟩

/-- **Its entries.** -/
def BKB.ents (k : BKB) : List Q4 := k.toCTpl.ents

/-- **Its start-up check.** -/
def BKB.okB (k : BKB) : Bool :=
  k.toCTpl.okB && decide (k.β ≤ k.a) && decide (k.β ≤ k.bb) && decide (k.nb ≤ 2 ^ k.β)

/-- `(Σ_{z<e} g^z·eq(r, z), g^e·eq(r, e))` by the bits of `e` (`wPreH`'s recursion with the factors
`(1 + r_i, g^{2^i}·r_i)`): at most four products a level. -/
def powPre : FE2 → List FE2 → ℕ → FE2 × FE2
  | g, r :: rs, e =>
    let q := powPre (mulE g g) rs (e / 2)
    let h0 := 1 + r
    let h1 := mulE g r
    (mulE (h0 + h1) q.1 + (if e % 2 = 1 then mulE h0 q.2 else 0), mulE (if e % 2 = 1 then h1 else h0) q.2)
  | g, [], e => (if e = 0 then 0 else 1, if e = 0 then 1 else g)

theorem gpw_eqAt (g r0 : FE2) (rs : List FE2) (x : ℕ) : gpw g x * eqAtF (r0 :: rs) x =
    (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2)) := by
  rw [eqAtF_succ]
  obtain ⟨q, rfl | rfl⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
  · rw [if_neg (by omega), if_neg (by omega), show 2 * q / 2 = q by omega, gpw_sq]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * q + 1) / 2 = q by omega, gpw, gpw_sq]
    ring

theorem powPre_eq : ∀ (r : List FE2) (g : FE2) (e : ℕ), e ≤ 2 ^ r.length →
    powPre g r e = (((List.range e).map fun z => gpw g z * eqAtF r z).sum, gpw g e * eqAtF r e)
  | [], g, e, he => by
    have : e = 0 ∨ e = 1 := by simp at he; omega
    rcases this with rfl | rfl <;> simp [powPre, gpw]
  | r0 :: rs, g, e, he => by
    have hq : e / 2 ≤ 2 ^ rs.length := by simp only [List.length_cons, pow_succ] at he; omega
    rw [powPre, powPre_eq rs (mulE g g) (e / 2) hq]
    simp only [mulE_eq]
    rw [show (fun z => gpw g z * eqAtF (r0 :: rs) z) =
      (fun x => (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2))) from
        funext (gpw_eqAt g r0 rs), gpw_eqAt g r0 rs e]
    have hS := fun q => sum_range_pairG (fun u => gpw (g * g) u * eqAtF rs u) (1 + r0) (r0 * g) q
    obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
    · have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [h]
      simp only [e1, e2, show (0 : ℕ) ≠ 1 from by decide, if_false, add_zero]
    · have e3 : (2 * q + 1) % 2 = 1 := by omega
      have e4 : (2 * q + 1) / 2 = q := by omega
      have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [range_add1 (2 * q), List.map_append, List.sum_append, h]
      simp only [e1, e2, e3, e4, if_true, show (0 : ℕ) ≠ 1 from by decide, if_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]

/-- **The template's sum on the low tables, closed form**: `p`, `r` the slot and word low coordinates. -/
def BKB.V0 (k : BKB) (fa : ℕ → FE2) (p r : List FE2) : FE2 :=
  let zr := eqAtF (r.drop k.β) 0
  let B := mulE (mulE (eqAtF (p.drop k.β) 0) zr) (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1
  let W := mulE zr (powPre k.g (r.take k.β) k.nb).1
  mulE (k.bo.foldl (fun s o => s + fa o) 0) B + mulE (mulE (fa k.ow) (eqAtF p k.iw)) W

theorem BKB.V0_eq (k : BKB) (fa : ℕ → FE2) (p r : List FE2) (hp : k.β ≤ p.length) (hr : k.β ≤ r.length)
    (hnb : k.nb ≤ 2 ^ k.β) :
    k.V0 fa p r = (k.tpl.map (qv fa (eqAtF p) (eqAtF r))).sum := by
  have hpt : (p.take k.β).length = k.β := by simp; omega
  have hrt : (r.take k.β).length = k.β := by simp; omega
  have hsp : ∀ z, z < 2 ^ k.β → eqAtF p z = eqAtF (p.take k.β) z * eqAtF (p.drop k.β) 0 := fun z hz => by
    rw [← eq_split p k.β z 0 hp hz, mul_zero, add_zero]
  have hsr : ∀ z, z < 2 ^ k.β → eqAtF r z = eqAtF (r.take k.β) z * eqAtF (r.drop k.β) 0 := fun z hz => by
    rw [← eq_split r k.β z 0 hr hz, mul_zero, add_zero]
  have hB : (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1 =
      ((List.range k.nb).map fun z => eqAtF (p.take k.β) z * eqAtF (r.take k.β) z).sum := by
    rw [wPreH_eq, wPre_eq _ _ _ (by rw [hpt, hrt]) (by rw [hpt]; exact hnb)]
  have hW : (powPre k.g (r.take k.β) k.nb).1 =
      ((List.range k.nb).map fun z => gpw k.g z * eqAtF (r.take k.β) z).sum := by
    rw [powPre_eq _ _ _ (by rw [hrt]; exact hnb)]
  unfold BKB.V0 BKB.tpl
  simp only [mulE_eq]
  rw [hB, hW, foldl_add_eq, zero_add, List.map_append, List.sum_append, sum_map_flatMap, List.map_map]
  congr 1
  · rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have hz' := lt_of_lt_of_le (List.mem_range.mp hz) hnb
    simp only [Function.comp_apply, qv]
    rw [hsp z hz', hsr z hz']
    ring
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply, qv]
    rw [hsr z (lt_of_lt_of_le (List.mem_range.mp hz) hnb)]
    ring

/-- The slot and word blocks' high weights (`CTpl.XH`, `CTpl.YH` of `toCTpl`, without building its template). -/
def BKB.XH (k : BKB) (m : List FE2) : FE2 := eqAtF ((m.drop k.a).drop k.L) (k.xb / 2 ^ (k.a + k.L))
def BKB.YH (k : BKB) (b : List FE2) : FE2 := eqAtF ((b.drop k.bb).drop k.L) (k.yb / 2 ^ (k.bb + k.L))

/-- **The kind's value** (`fa` the matrices' weights, `m`, `b` the slot and word points). -/
def BKB.valW (k : BKB) (fa : ℕ → FE2) (m b : List FE2) : FE2 :=
  clsCombF k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (k.V0 fa (m.take k.a) (b.take k.bb)) 0 0

/-- **The `BITS` kind is the sum of its entries.** -/
theorem BKB.valW_eq (k : BKB) (hok : k.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) : k.valW fa m b = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [BKB.okB, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hc, hβa⟩, hβb⟩, hnb⟩ := hok
  have hc2 := hc
  simp only [CTpl.okB, Bool.and_eq_true, decide_eq_true_eq] at hc2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hbb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc2
  have ha' : k.a + k.L ≤ 20 := by simpa [BKB.toCTpl] using ha
  have hbb' : k.bb + k.L ≤ 21 := by simpa [BKB.toCTpl] using hbb
  unfold BKB.valW BKB.ents
  rw [class_eq fa m b k.toCTpl (by simp only [BKB.toCTpl]; omega) (by simp only [BKB.toCTpl]; omega) hc,
    clsCombF_eq]
  simp only [BKB.toCTpl, sglCov_ents, List.map_nil, List.sum_nil]
  rw [k.V0_eq fa _ _ (by simp [hm]; omega) (by simp [hb]; omega) hnb]
  rfl

end Lvm6.V

end ScopeLvm6VPhiBK

section ScopeLvm6NodeChildOk
-- New for lvm6 (WP NODE2). `ChildOk` from the node circuit's composed HARs: the link, header and signature
-- fields from `Q_link`/`Q_sig` (CA's `childLink6`) and CB's trace digest, the grinds from the PoW lanes, and
-- V1's decision `F6` from the phase runs (CB, CD) with the commitment, ring and opening phases (CC) named.







/-!
# `ChildOk` from the node circuit (WP NODE2)

The proofs use the HAR interfaces only (`Runs`, `Har`/`HarIn` conclusions, `childLink6`'s and
`traceDigest6`'s statements), never a gadget's rows.

* **Transcript values as events.** V1's decision `F6` replays `prog6` on the values `NV.val` read off the
  proof (`V.replay`, values `V.Val`). `afterV` is `VerifierProgram.after` on values, with `replay`'s
  extra checks (a cap's shape, an opening's commitment index and positions). `replay_of_afterV`,
  `afterV_bind_append`, and **`afterV_of_runs`**: a phase that `Runs` on its slots, on values without
  openings whose events (`toEv`) match the slots, returns on those values.
* **`replay_prog6`**: `prog6` replays to `true` on `vc ++ vt ++ vs ++ vy ++ vr ++ vo` when each phase
  returns on its segment, the `J₀` bound holds and the opening returns `true`.
* **`dec_of_runs`**: the `dec` field for `phases6 (typedPhase6 · ∘ tyOf) ring whir` from the runs of
  `node6E_har` (tree, sponge caller and link, typed), with named hypotheses for the parts without a
  placed gadget: the value split (`EvMatch` bridge, NODE §7 (i)), the commitment phase (lanes only),
  and `htail`: ring switching (CC-5′) and the opening (CC-2/CC-3 per level, CC-8; CCV/CC8).
* **`powOK6_of_lanes`**: the PoW rows' conclusion on the stream lanes gives `PowOK6`.
* **`linkHdrSig6`**: `childLink6`'s conclusion at `planOf P17`, CB-4's trace digest and the digest cells
  give `link`, `hdr`, `sig`. **`childOk_of_node`** assembles the five fields.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QK.W Lvm.QSig Lvm.QLink
open LeanVM.Parameters

/-! ## Transcript values as events -/

/-- The event a transcript value stands for (a cap's matrix words are not observed). -/
def toEv : V.Val → Ev
  | .e x => .read x
  | .c x => .sample x
  | .cap ht w => .commit ht w fun _ ↦ []
  | .rows _ _ r => .query r

/-- No value is an opening. -/
def NoRows (vs : List V.Val) : Prop := ∀ v ∈ vs, ∀ i ps r, v ≠ .rows i ps r

/-- **`after` on transcript values**, with `replay`'s checks. -/
def afterV {α : Type} : VerifierProgram α → List V.Val → Option (VerifierProgram α)
  | p, [] => some p
  | .read k, .e x :: tr => afterV (k x) tr
  | .sample k, .c x :: tr => afterV (k x) tr
  | .commit ht w k, .cap ht' w' :: tr => if ht = ht' ∧ w = w' then afterV k tr else none
  | .query i ps k, .rows i' ps' r :: tr => if i = i' ∧ ps = ps' then afterV (k r) tr else none
  | _, _ :: _ => none

theorem replay_of_afterV : ∀ (p : VerifierProgram Bool) (vs : List V.Val),
    afterV p vs = some (.ret true) → V.replay p vs = true
  | p, [], h => by
    simp only [afterV, Option.some.injEq] at h
    subst h
    rfl
  | p, v :: vs, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact replay_of_afterV _ vs h
      | (split at h
         · rename_i hc
           obtain ⟨rfl, rfl⟩ := hc
           simp only [V.replay, beq_self_eq_true, Bool.and_self, Bool.true_and]
           exact replay_of_afterV _ vs h
         · simp at h)

theorem afterV_append {α : Type} : ∀ (p : VerifierProgram α) (l₁ l₂ : List V.Val),
    afterV p (l₁ ++ l₂) = (afterV p l₁).bind fun q ↦ afterV q l₂
  | p, [], l₂ => by simp [afterV]
  | p, v :: l₁, l₂ => by
    cases p <;> cases v <;> simp only [List.cons_append, afterV, Option.bind_none]
    all_goals first
      | exact afterV_append _ l₁ l₂
      | (split
         · exact afterV_append _ l₁ l₂
         · rfl)

theorem afterV_bind_of {α β : Type} (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α)
    (l : List V.Val) {q : VerifierProgram α}, afterV p l = some q → afterV (p.bind f) l = some (q.bind f)
  | p, [], _, h => by simp only [afterV, Option.some.injEq] at h; simp [afterV, h]
  | p, v :: vs, _, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact afterV_bind_of f _ vs h
      | (split at h
         · rename_i hc
           simp only [VerifierProgram.bind, afterV, hc, and_self, ↓reduceIte]
           exact afterV_bind_of f _ vs h
         · simp at h)

/-- After a return of `p` on `l₁`, `p >>= f` runs `f` on `l₂`. -/
theorem afterV_bind_append {α β : Type} (f : α → VerifierProgram β) {p : VerifierProgram α}
    {l₁ : List V.Val} {a : α} (h : afterV p l₁ = some (.ret a)) (l₂ : List V.Val) :
    afterV (p >>= f) (l₁ ++ l₂) = afterV (f a) l₂ := by
  rw [afterV_append, show p >>= f = p.bind f from rfl, afterV_bind_of f p l₁ h]
  rfl

/-- Without openings, `afterV` is `after` on the events. -/
theorem afterV_of_after {α : Type} : ∀ (p : VerifierProgram α) (vs : List V.Val) {q : VerifierProgram α},
    NoRows vs → p.after (vs.map toEv) = some q → afterV p vs = some q
  | p, [], _, _, h => by simpa [afterV, VerifierProgram.after] using h
  | p, v :: vs, _, hn, h => by
    have hn' : NoRows vs := fun w hw ↦ hn w (List.mem_cons_of_mem _ hw)
    cases v with
    | rows i ps r => exact absurd rfl (hn _ (by simp) i ps r)
    | _ =>
      cases p <;> simp only [List.map_cons, toEv, VerifierProgram.after, reduceCtorEq] at h
      all_goals first
        | exact afterV_of_after _ vs hn' h
        | (split at h
           · rename_i hc
             simp only [afterV, hc, and_self, ↓reduceIte]
             exact afterV_of_after _ vs hn' h
           · simp at h)

/-- **A phase that runs on its slots returns on matching values.** -/
theorem afterV_of_runs {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : Runs M lay p P) (hp : PowLay M lay) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M lay (vs.map toEv)) : ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h hp _ he
  exact ⟨out, afterV_of_after p vs hn h1, h2⟩

theorem afterV_require {c : Prop} [Decidable c] (hc : c) :
    afterV (VerifierProgram.require c) [] = some (.ret ()) := by
  simp [afterV, VerifierProgram.require, hc]

/-! ## `prog6` from its phases -/

/-- **`prog6` replays to `true`** on the concatenated phase segments. -/
theorem replay_prog6 (Φ : Phases) (sh : Shape) (vk : Digest) (x : List UInt8)
    {vc vt vs vy vr vo : List V.Val} {c0 : StackClaim6} {t s : TreeOut} {ty : List StackClaim6}
    {cl : StackClaim6}
    (hc : afterV (Φ.commit sh) vc = some (.ret c0))
    (ht : afterV (Φ.tree sh (hdrView sh x)) vt = some (.ret t))
    (hs : afterV (Φ.sponge sh (hdrView sh x)) vs = some (.ret s))
    (hy : afterV (Φ.typed sh (hdrView sh x)) vy = some (.ret ty))
    (hJ : [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
    (hr : afterV (Φ.ring sh [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl))
    (hw : afterV (Φ.whir sh cl) vo = some (.ret true)) :
    V.replay (prog6 Φ sh vk x) (vc ++ (vt ++ (vs ++ (vy ++ (vr ++ vo))))) = true := by
  apply replay_of_afterV
  have hb : afterV (batchJ Φ sh [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) := by
    rw [batchJ, ← List.nil_append vr, afterV_bind_append _ (afterV_require hJ)]
    exact hr
  rw [prog6, afterV_bind_append _ hc, rest6, afterV_bind_append _ ht, afterV_bind_append _ hs,
    afterV_bind_append _ hy, afterV_bind_append _ hb]
  exact hw

/-! ## The node's phases from the runs -/

theorem treeShape_P17 : K.TreeShapeOK P17 := by unfold K.TreeShapeOK; decide

/-- At `P17` the tree phase is `treeProg 18`, its output mapped by `toS`. -/
theorem treeProgS6_P17 (x : Hdr) :
    K.treeProgS6 P17 x = K.treeProg 18 >>= fun out ↦ pure (K.toS 18 x.h out) := by
  rw [K.treeProgS6, if_pos treeShape_P17, if_pos (by decide)]
  rfl

theorem contRows6_eq : SP.contRows6 = rowsBK2 2954 3471 3936 := rfl

/-- At `P17` the sponge phase is the caller, then the link, mapped by `spS`. -/
theorem spongePhase6_P17 (x : Hdr) : SP.spongePhase6 P17 x = SP.spongeBody := by
  rw [SP.spongePhase6, if_pos ⟨by decide, rfl⟩]

variable {M : Mem}

theorem tree_afterV {x : Hdr} {P : K.TreeOut → Prop}
    (h : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) P)
    (hp : PowLay M (layItems (treeItems 18) aTree)) {vt : List V.Val} (hn : NoRows vt)
    (he : EvMatch M (layItems (treeItems 18) aTree) (vt.map toEv)) :
    ∃ t, afterV (K.treeProgS6 P17 x) vt = some (.ret t) ∧ ∃ o, P o ∧ t = K.toS 18 x.h o := by
  have hR : Runs M (layItems (treeItems 18) aTree ++ []) (K.treeProgS6 P17 x)
      fun t ↦ ∃ o, P o ∧ t = K.toS 18 x.h o := by
    rw [treeProgS6_P17]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

theorem sponge_afterV {x : Hdr} {P : K.SpOut → Prop} {Q : SP.LinkOut → Prop}
    (hs : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) P)
    (hl : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2954 3471 3936)) Q)
    (hp : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp)) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (vs.map toEv)) :
    ∃ s, afterV (SP.spongePhase6 P17 x) vs = some (.ret s) ∧ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
  have hlay : layItems (KB.spItemsB 12 ++ linkItems 12) aSp =
      layItems (KB.spItemsB 12) aSp ++ (layItems (linkItems 12) aLink ++ []) := by
    rw [layItems_append, List.append_nil]
    rfl
  have hR : Runs M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (SP.spongePhase6 P17 x)
      fun s ↦ ∃ o lk, P o ∧ Q lk ∧ s = SP.spS o lk := by
    rw [spongePhase6_P17, SP.spongeBody, hlay, contRows6_eq]
    exact runs_bind hs fun o ho ↦ runs_bind hl fun lk hlk ↦ runs_pure ⟨o, lk, ho, hlk, rfl⟩
  exact afterV_of_runs hR hp hn he

theorem typed_afterV {i : Lvm6.Ty.TyInst6} {L : Lvm.M3.Lay} {P : Lvm6.Ty.OpenClaimsE → Prop} {lay : List LEv}
    (hL : L = Lvm6.Ty.L6) (h : Runs M lay (Lvm6.Ty.typedProgE i.Ti L i.pw i.acc) P) (hp : PowLay M lay)
    {vy : List V.Val} (hn : NoRows vy) (he : EvMatch M lay (vy.map toEv)) :
    ∃ ty, afterV (Lvm6.Ty.typedPhase6 P17 i) vy = some (.ret ty) ∧ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
  subst hL
  have hR : Runs M (lay ++ []) (Lvm6.Ty.typedPhase6 P17 i) fun ty ↦ ∃ o, P o ∧ ty = Lvm6.Ty.claimsOnStack o := by
    rw [Lvm6.Ty.typedPhase6, if_pos (by decide)]
    exact runs_bind h fun o ho ↦ runs_pure ⟨o, ho, rfl⟩
  rw [List.append_nil] at hR
  exact afterV_of_runs hR hp hn he

/-! ## The decision -/

theorem phases6_sponge {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6 ty r w).sponge = SP.spongePhase6 := rfl

theorem phases6_typed {ty : Shape → Hdr → VerifierProgram (List StackClaim6)}
    {r : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {w : Shape → StackClaim6 → VerifierProgram Bool} : (phases6 ty r w).typed = ty := rfl

/-- The header view `F6` replays `prog6` at: `hdrView` of the proof's first `hdrLen` bytes. -/
def hdrOf6 (π : ByteArray) : Hdr := hdrView P17 ((Lvm.Replay.bl π).take (V.hdrLen (toV P17)))

/-- **The `dec` field from the phase runs** (`node6E_har`'s conclusions at the node's lanes). The value
split `hsplit` with its `EvMatch`/`NoRows`/`PowLay` facts is the stream-lane bridge (NODE §7 (i)); the
commitment phase `hc` (lanes only) and `htail` (CC's ring and opening) are named. The typed run `hY` and
`htail` are taken at the header `F6` replays, `hdrOf6 π` (N4-tail: the typed instance's `pw`, `acc` and the
tree's root claims depend on the header, so a `∀ x` form could not be met). -/
theorem dec_of_runs {tyOf : Hdr → Lvm6.Ty.TyInst6}
    {ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6}
    {whir : Shape → StackClaim6 → VerifierProgram Bool} {vk : Digest} {π : ByteArray} {acc : List V.NV}
    {L : Lvm.M3.Lay} (hL : L = Lvm6.Ty.L6)
    {Pt : K.TreeOut → Prop} {Ps : K.SpOut → Prop} {Pl : SP.LinkOut → Prop} {Py : Lvm6.Ty.OpenClaimsE → Prop}
    {layY : List LEv}
    (hT : Runs M (layItems (treeItems 18) aTree) (K.treeProg 18) Pt)
    (hS : Runs M (layItems (KB.spItemsB 12) aSp) (KB.spCaller6Multi 12) Ps)
    (hK : Runs M (layItems (linkItems 12) aLink) (ksLinkProgE2 12 10 (rowsBK2 2954 3471 3936)) Pl)
    (hY : Runs M layY (Lvm6.Ty.typedProgE (tyOf (hdrOf6 π)).Ti L (tyOf (hdrOf6 π)).pw (tyOf (hdrOf6 π)).acc) Py)
    {vc vt vs vy vr vo : List V.Val}
    (hsplit : (acc.map (V.NV.val π)).reverse = vc ++ (vt ++ (vs ++ (vy ++ (vr ++ vo)))))
    (hpT : PowLay M (layItems (treeItems 18) aTree)) (hnT : NoRows vt)
    (heT : EvMatch M (layItems (treeItems 18) aTree) (vt.map toEv))
    (hpS : PowLay M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp)) (hnS : NoRows vs)
    (heS : EvMatch M (layItems (KB.spItemsB 12 ++ linkItems 12) aSp) (vs.map toEv))
    (hpY : PowLay M layY) (hnY : NoRows vy) (heY : EvMatch M layY (vy.map toEv))
    {c0 : StackClaim6} (hc : afterV (commit6 P17) vc = some (.ret c0))
    (htail : ∀ ot os lk oy, Pt ot → Ps os → Pl lk → Py oy →
      let t := K.toS 18 (hdrOf6 π).h ot; let s := SP.spS os lk; let ty := Lvm6.Ty.claimsOnStack oy
      [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ P17.J₀ ∧
      ∃ cl, afterV (ring P17 [t.slices, s.slices] (stackedOf c0 t s ty)) vr = some (.ret cl) ∧
        afterV (whir P17 cl) vo = some (.ret true)) :
    F6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk π acc = true := by
  unfold F6
  rw [hsplit]
  have ex : hdrOf6 π = hdrView P17 ((Lvm.Replay.bl π).take (V.hdrLen (toV P17))) := rfl
  rw [ex] at hY htail
  generalize (Lvm.Replay.bl π).take (V.hdrLen (toV P17)) = xb at hY htail ⊢
  obtain ⟨t, ht, ot, hot, rfl⟩ := tree_afterV (x := hdrView P17 xb) hT hpT hnT heT
  obtain ⟨s, hs, os, lk, hos, hlk, rfl⟩ := sponge_afterV (x := hdrView P17 xb) hS hK hpS hnS heS
  obtain ⟨ty, hy, oy, hoy, rfl⟩ := typed_afterV (i := tyOf (hdrView P17 xb)) hL hY hpY hnY heY
  obtain ⟨hJ, cl, hr, hw⟩ := htail ot os lk oy hot hos hlk hoy
  refine replay_prog6 (phases6 (fun sh x ↦ Lvm6.Ty.typedPhase6 sh (tyOf x)) ring whir) P17 vk xb
    (vc := vc) (vt := vt) (vs := vs) (vy := vy) ?_ ?_ ?_ ?_ hJ hr hw
  · exact hc
  · exact ht
  · rw [phases6_sponge]
    exact hs
  · rw [phases6_typed]
    exact hy

/-! ## The grinds -/

/-- **The PoW rows' conclusion** (SLOT): every ground draw's PoW lane (answer word 2) passes its grind. -/
def PowLanes6 (P : List PE6) (ws : List Word) : Prop :=
  ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → lw ws (ansLane6 P i + 2) < 2 ^ (64 - g)

/-- **`pow` from the PoW lanes.** -/
theorem powOK6_of_lanes {P : List PE6} {ws : List Word} (hS : streamOkL6 P = true)
    (hw : hashedLen6 P ≤ 8 * ws.length) (h : PowLanes6 P ws) : PowOK6 P (decode6 P ws) := by
  intro i hi st g hk
  have ha := aOf_lanes6 hS hw hi
  have hb := ansLane6_bound hS hw (e := i) hi
  have hl : ((ws.drop (ansLane6 P i)).take 4).length = 4 := by
    rw [List.length_take, List.length_drop]; omega
  have e := Lvm.QLink.u64At_digest hl ha (k := 2) (by norm_num)
  rw [Lvm.QLink.lw_of_slice (ws := ws) (a := ansLane6 P i) (n := 4) (l := 2) (by norm_num) (by omega)] at e
  have e2 : Lvm6.Q.powLane (aOf (decode6 P ws) i) = lw ws (ansLane6 P i + 2) := e
  rw [Lvm6.Q.powOK, e2]
  exact decide_eq_true (h i hi st g hk)

/-! ## Link, header, signature -/

end Lvm6.Node

end ScopeLvm6NodeChildOk

section ScopeLvm6QCFinB
-- New for lvm6 (WP CC8, second slice). The level-0 weight cell of `wFinG` (NODE §6a (i)): the
-- λ₀-batch of the stack claims' weights at the WHIR point (`w₀ cl`, rotated: the level-0 rounds'
-- challenges are the stack index's top six bits), from one weight gadget per claim; with the
-- gadgets of the `eq`-point claims (FORMAT6 §6.5's tree claims 2–14) and of the ring claims (CC-7).




/-!
# The level-0 weight cell (CC8)

**Statements** (Category A, CC8):
* `ClaimAt Pre cl G`: on memories with `Pre`, `G x` is the claim's weight `cl.1` at the cells `x`.
* **`WBatchStmt G`** (CC-8b): for claims `cs` with weight gadgets `Gs` (`ClaimAt`, one each), a cell
  holding `λ₀`, and the batch affine in its 24 variables (W1's `whirSpecD` hypothesis), `G Gs lc`
  meets `WAt Pre (w₀ (batch λ₀ cs))`.

**Gadgets and proofs**: `wBatchG` (one call per claim gadget at the point `τ ++ α₀`, then Horner at
`λ₀`, CC-6b's form), **`wBatchHar`** (W1's `w₀` reads its point through `padD`; `WAt` asks only at `τ`
of `w₀`'s 18 variables, where `padD (α₀ ++ τ)` is the point itself: `padD_self`, `MA_ofFn_getD`);
`eqPtG`/`eqClaimG`, **`eqClaim_ok`** (`(eqPt a ·, v)`, the claim's point as cells); `ringClaimG`,
**`ringClaim_ok`** (`ringClaim μ r sv [] f g`, CC-7's gadget).
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-! ## Statements -/

/-- **A claim's weight gadget** on memories with `Pre`: at the cells `x`, the weight `cl.1`. -/
def ClaimAt (Pre : Mem → Prop) (cl : Ring.Claim) (G : List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun o ↦ ev2 M o = cl.1 (x.map (ev2 M))

/-- **CC-8b, the level-0 weight cell** (statement). -/
def WBatchStmt (G : List (List C2 → Cell → BM C2) → C2 → List RndC → List C2 → Cell → BM C2) :
    Prop :=
  ∀ (cs : List Ring.Claim) (Gs : List (List C2 → Cell → BM C2)) (lam : E2) (lc : C2)
    (Pre : Mem → Prop), List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs →
    (∀ M, Pre M → ev2 M lc = lam) →
    Whir.MA 22 (fun y ↦ (Ring.batch lam cs).1 (y.drop 5 ++ y.take 5)) →
    WAt Pre (Whir.w₀ (Ring.batch lam cs)) (G Gs lc)

/-! ## The batch -/

/-- **The level-0 weight cell**: each claim's gadget at the point `τ ++ α₀` (W1's `w₀` rotation),
then Horner at `λ₀`. -/
def wBatchG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2)
    (gate : Cell) : BM C2 :=
  mapB (fun G ↦ G (τ ++ rc.map (·.α)) gate) Gs >>= fun ws ↦ g2Zero lc >>= fun z ↦ hornerG z lc ws

theorem hsA_mapClaims {Pre : Mem → Prop} (hP : Pre M) (x : List C2) {gate : Cell}
    (hg : gate.val M = 1) : ∀ {Gs : List (List C2 → Cell → BM C2)} {cs : List Ring.Claim},
    List.Forall₂ (fun G cl ↦ ClaimAt Pre cl G) Gs cs →
    HsA c M (mapB (fun G ↦ G x gate) Gs) fun ws ↦ ws.map (ev2 M) = cs.map fun cl ↦ cl.1 (x.map (ev2 M))
  | [], [], _ => hsA_pure rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 =>
    hsA_bind (h1 c M hP x gate hg) fun w hw ↦ hsA_bind (hsA_mapClaims hP x hg h2) fun ws hws ↦
      hsA_pure (by rw [List.map_cons, List.map_cons, hw, hws])

/-- A table affine in its first `n` variables stays so when read on the first `n` entries, zero-padded. -/
theorem MA_ofFn_getD : ∀ (n : ℕ) (f : List E2 → E2), Whir.MA n f →
    Whir.MA n fun y ↦ f (List.ofFn fun i : Fin n ↦ y.getD i 0)
  | 0, _, _ => trivial
  | n + 1, f, h => by
    have hc : ∀ (X : E2) (x : List E2), (List.ofFn fun i : Fin (n + 1) ↦ (X :: x).getD i 0) =
        X :: List.ofFn fun i : Fin n ↦ x.getD i 0 := fun X x ↦ by simp [List.ofFn_succ]
    refine ⟨fun X x ↦ ?_, fun X ↦ ?_⟩
    · simp only [hc]
      exact h.1 X _
    · simp only [hc]
      exact MA_ofFn_getD n (fun y ↦ f (X :: y)) (h.2 X)

/-- `padD` is the identity on lists of length 22. -/
theorem padD_self {y : List E2} (hy : y.length = 22) : Whir.padD y = y :=
  List.ext_getElem (by simp [Whir.padD, hy]) fun i h1 h2 ↦ by
    simp only [Whir.padD, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ h2]

/-- **CC-8b proved** (on W1's padded `w₀`, at points of `w₀`'s 17 variables). -/
theorem wBatchHar : WBatchStmt wBatchG := by
  intro cs Gs lam lc Pre hGs hlc hma c M hP rc rs hr hl τ hτ gate hgate
  unfold wBatchG
  refine hsA_bind (hsA_mapClaims hP _ hgate hGs) fun ws hws ↦
    hsA_bind (hsA_of_hs (hs_g2Zero lc)) fun z hz ↦ hsA_of_hs (hs_mono (hs_hornerG hz lc ws)
      fun o ho ↦ ?_)
  have hα : (rs.map (·.α)).length = 5 := by rw [List.length_map, hl]
  have hma' : Whir.MA ((rs.map (·.α)).length + 17) (Whir.w₀ (Ring.batch lam cs)).2 := by
    rw [hα]
    exact MA_ofFn_getD 22 _ hma
  rw [wFolds_snd 5 rs _ hl, foldsT_MA _ _ 17 hma']
  have hτ' : τ.length = 17 := hτ
  have hpad : Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M)) = (rs.map (·.α)) ++ τ.map (ev2 M) :=
    padD_self (by rw [List.length_append, hα, List.length_map, hτ'])
  show ev2 M o = (Ring.batch lam cs).1 ((Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).drop 5 ++
    (Whir.padD ((rs.map (·.α)) ++ τ.map (ev2 M))).take 5)
  rw [hpad, List.drop_left' hα, List.take_left' hα]
  have hx : (τ ++ rc.map (·.α)).map (ev2 M) = τ.map (ev2 M) ++ rs.map (·.α) := by
    rw [List.map_append, rndsRep_alpha hr]
  have hd := dotF_powersF lam (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [List.length_map] at hd
  show ev2 M o = dotF (powersF lam cs.length) (cs.map fun cl ↦ cl.1 (τ.map (ev2 M) ++ rs.map (·.α)))
  rw [hd, ← hx, ← hws, ← hlc M hP]
  show FE2.toE2 (o.val M) = _
  rw [ho, toE2_polyEvalF, List.map_map]
  rfl

/-! ## The `eq`-point claims -/

/-- `∏ (1 + a_i + x_i)` over the shorter of the two lists (`eqPt`, characteristic 2). -/
def eqPtG (z one : C2) : List C2 → List C2 → BM C2
  | ai :: a, xi :: x => g2Add ai xi >>= fun s ↦ g2Add one s >>= fun f ↦ eqPtG z one a x >>= fun p ↦
      g2Mul f p z
  | _, _ => pure one

theorem hs_eqPtG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) : ∀ a x : List C2,
    Hs c M (eqPtG z one a x) fun r ↦ ev2 M r = eqPt (a.map (ev2 M)) (x.map (ev2 M))
  | [], _ => hs_pure (by simp [eqPt, hone])
  | _ :: _, [] => hs_pure (by simp [eqPt, hone])
  | ai :: a, xi :: x => hs_bind (hs_g2Add ai xi) fun s hs ↦ hs_bind (hs_g2Add one s) fun f hf ↦
    hs_bind (hs_eqPtG hz hone a x) fun p hp ↦ hs_mono (hs_g2Mul f p z) fun r hr ↦ by
      rw [ev2_mul hr, ev2_of_zero hz, add_zero, ev2_add hf, ev2_add hs, hone, hp]
      simp only [eqPt, List.map_cons, List.zipWith_cons_cons, List.prod_cons]
      linear_combination (-(ev2 M ai * ev2 M xi) *
        (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (a.map (ev2 M)) (x.map (ev2 M))).prod) *
          two_E2

/-- **An `eq`-point claim's gadget** (one instance per claim; the point `a` as cells). -/
def eqClaimG (a : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one a x

/-- **`ClaimAt` for an `eq`-point claim** whose point the cells `a` hold on `Pre`. -/
theorem eqClaim_ok (Pre : Mem → Prop) (a : List C2) (al : List E2) (v : E2)
    (ha : ∀ M, Pre M → a.map (ev2 M) = al) :
    ClaimAt Pre ((fun pt ↦ eqPt al pt), v) (eqClaimG a) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) a x) fun r hr ↦ ?_)
  rw [hr, ha M hP]

/-! ## The ring claims -/

/-- **A ring claim's gadget**: CC-7's `ring_weight` at the point's first `μ` coordinates. -/
def ringClaimG (μ : ℕ) (r f g : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  ringWeightGen r (x.take μ) f g gate

/-- **`ClaimAt` for a ring claim** (`ringOf`'s form, no selector): the point and the maps as cells. -/
theorem ringClaim_ok (Pre : Mem → Prop) (μ : ℕ) (r f g : List C2) (rv sv fv gv : List E2)
    (hr : ∀ M, Pre M → r.map (ev2 M) = rv ∧ f.map (ev2 M) = fv ∧ g.map (ev2 M) = gv) :
    ClaimAt Pre (Ring.ringClaim μ rv sv [] fv gv) (ringClaimG μ r f g) := by
  intro c M hP x gate hg
  refine hsA_mono (ringWeightHar c M r (x.take μ) f g gate hg) fun o ho ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hr M hP
  rw [ho, h1, h2, h3, List.map_take]
  simp [Ring.ringClaim, eqEvalF]

end Lvm6.QC

end ScopeLvm6QCFinB
