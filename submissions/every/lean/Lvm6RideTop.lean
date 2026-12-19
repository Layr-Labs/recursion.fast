-- New for M-c3f (C7 stage 2, package 3, E-assembly item 1, step 2): the driver invariant of `drv` and its end and
-- join obligations (`EndOKD`, `JoinOKD` of `Lvm6RideAsm`, with the forward state invariant `SI` added by M-c3f).
import Lvm6RideEnds2

/-!
# The driver invariant of the real driver (`directions/M-c3f/DESIGN.md`)

* `Good`: well-formed logs (no repeated entry; an end after its join; a fresh join after its ancestors' ends).
* `SIr`: the forward state invariant (lengths of the state's lists; those an end writes keyed on the end's entry).
* `Out`: the output relation of each terminal rider (`wire`, `spEnd`, `spOut`, `link`); `Tied`: the sponge's tied
  lanes (static, `r`, `v` are never written by an end).
* `DIr`: `Good` ∧ `Tied` ∧ the outputs of the ended riders ∧ the start claims of the pending riders (not joined,
  all ancestors ended).
* **`joinOK`**: `JoinOKD (drv …) (FrR Ti W) (DIr Ti W) SIr`.
* **`endOK`**: `EndOKD (drv …) C (FrR Ti W) (DIr Ti W) SIr DepP εS 0`, from the eight end cases of `Lvm6RideEnds`,
  `Lvm6RideEnds2` with `A := DIr lg d ∧ R`, the pure step `di_end`/`di_next`, and the keep facts.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.KG (SpongeLink ksMsg ksSplitN)
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal

variable {β : Type}

/-! ## Logs -/

/-- **Well-formed logs** (latest entry first). -/
def Good : List LogE → Prop
  | [] => True
  | e :: lg => Good lg ∧ e ∉ lg ∧ (e.1 = false → (true, e.2) ∈ lg) ∧
      (e.1 = true → ∀ a ∈ ancestors e.2, (false, a) ∈ lg)

instance decGood : (lg : List LogE) → Decidable (Good lg)
  | [] => isTrue trivial
  | e :: lg =>
    haveI := decGood lg
    inferInstanceAs (Decidable (Good lg ∧ e ∉ lg ∧ (e.1 = false → (true, e.2) ∈ lg) ∧
      (e.1 = true → ∀ a ∈ ancestors e.2, (false, a) ∈ lg)))

theorem good_false_true : ∀ {lg : List LogE}, Good lg → ∀ {r : Ride.Rider}, (false, r) ∈ lg → (true, r) ∈ lg
  | [], _, _, h => by simp at h
  | _ :: lg, hg, r, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e; exact List.mem_cons_of_mem _ (hg.2.2.1 rfl)
    · exact List.mem_cons_of_mem _ (good_false_true hg.1 h)

theorem good_true_anc : ∀ {lg : List LogE}, Good lg → ∀ {r : Ride.Rider}, (true, r) ∈ lg →
    ∀ a ∈ ancestors r, (false, a) ∈ lg
  | [], _, _, h, _, _ => by simp at h
  | _ :: lg, hg, r, h, a, ha => by
    rcases List.mem_cons.1 h with e | h
    · subst e; exact List.mem_cons_of_mem _ (hg.2.2.2 rfl a ha)
    · exact List.mem_cons_of_mem _ (good_true_anc hg.1 h a ha)

theorem mem_of_true_cons {x r : Ride.Rider} {lg : List LogE} (h : (false, x) ∈ (true, r) :: lg) :
    (false, x) ∈ lg := by
  simpa using h

theorem mem_of_false_cons {x r : Ride.Rider} {lg : List LogE} (h : (false, x) ∈ (false, r) :: lg) (hne : x ≠ r) :
    (false, x) ∈ lg :=
  (List.mem_cons.1 h).resolve_left fun e ↦ hne (congrArg Prod.snd e)

theorem anc_wire : ∀ a ∈ ancestors .wire, a = .zc := by decide
theorem anc_spL1 : ∀ a ∈ ancestors .spL1, a = .spL0 := by decide
theorem anc_spL2 : ∀ a ∈ ancestors .spL2, a ≠ .spL1 → a ∈ ancestors .spL1 := by decide
theorem anc_spL3 : ∀ a ∈ ancestors .spL3, a ≠ .spL2 → a ∈ ancestors .spL2 := by decide
theorem anc_spL4 : ∀ a ∈ ancestors .spL4, a ≠ .spL3 → a ∈ ancestors .spL3 := by decide
theorem anc_spL5 : ∀ a ∈ ancestors .spL5, a ≠ .spL4 → a ∈ ancestors .spL4 := by decide
theorem anc_spEnd : ∀ a ∈ ancestors .spEnd, a ≠ .spL5 → a ∈ ancestors .spL5 := by decide

/-! ## The forward state invariant -/

/-- The lengths fixed by the preamble (and `cl`'s shape, kept by the sponge layers' ends). -/
def Sh0 (d : RSt) : Prop :=
  d.τ.length = Lvm.Typed.xVars ∧ d.r.length = hS ∧ d.v.length = 25 ∧ d.sl.length = 7 ∧
    d.kchal.length = hS + 5 ∧ KB.ClaimShapeG hS 2 d.cl

/-- The lengths an end writes, once it has ended. -/
def Key (lg : List LogE) (d : RSt) : Prop :=
  ((false, Ride.Rider.zc) ∈ lg → d.rx.length = Lvm.Typed.xVars) ∧
  ((false, Ride.Rider.wire) ∈ lg → d.ry.length = Lvm.Typed.yVars ∧ d.rv.length = 4) ∧
  ((false, Ride.Rider.spOut) ∈ lg → d.ϱm.length = 8) ∧
  ((false, Ride.Rider.spEnd) ∈ lg → d.en.ϱ.length = 8 ∧ d.en.pt.length = hS + 8 ∧ d.en.s.length = 64) ∧
  ((false, Ride.Rider.link) ∈ lg → d.lpt.length = hS)

/-- **The forward state invariant** of `drv` (outside doom, for every log). -/
def SIr (lg : List LogE) (d : RSt) : Prop := Sh0 d ∧ Key lg d

theorem key_true {r : Ride.Rider} {lg : List LogE} {d : RSt} (h : Key lg d) : Key ((true, r) :: lg) d :=
  ⟨fun h' ↦ h.1 (mem_of_true_cons h'), fun h' ↦ h.2.1 (mem_of_true_cons h'),
    fun h' ↦ h.2.2.1 (mem_of_true_cons h'), fun h' ↦ h.2.2.2.1 (mem_of_true_cons h'),
    fun h' ↦ h.2.2.2.2 (mem_of_true_cons h')⟩

/-! ## The driver invariant -/

section DI

variable (Ti : Ty.TInst6) (W : WitR β)

/-- The output relation of each terminal rider (on its end's fields; `True` for the others, whose outputs are the
next rider's start claim). -/
def Out : Ride.Rider → RSt → β → Prop
  | .wire, d, q => RegsZ Ti (W.z q) d.ry d.rv
  | .spEnd, d, q => SlicesTrue6 (hS + 8) (W.qk q) d.en.pt d.en.s
  | .spOut, d, q => stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout
  | .link, d, q => KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals
  | _, _, _ => True

/-- The sponge's tied lanes at the caller's point (static). -/
def Tied (d : RSt) (q : β) : Prop := ∀ l < 25, stepMleK hS d.r (fun x ↦ W.Y q x l) = d.v.getD l 0

/-- **The driver invariant** of `drv`. -/
def DIr (lg : List LogE) (d : RSt) (q : β) : Prop :=
  Good lg ∧ Tied W d q ∧ (∀ r, (false, r) ∈ lg → Out Ti W r d q) ∧
    ∀ r, (true, r) ∉ lg → (∀ a ∈ ancestors r, (false, a) ∈ lg) → drvStart r d = FrR Ti W r d [] q

/-- **The joins** of `drv`. -/
theorem joinOK (pw : ℕ → Lvm.FK) (acc : List E2 × E2) : JoinOKD (drv Ti pw acc) (FrR Ti W) (DIr Ti W) SIr := by
  refine ⟨fun r lg d q hs hd ↦ ⟨hd.1.1, hd.2.1, fun r' h ↦ hd.2.2.1 r' (List.mem_cons_of_mem _ h),
    fun r' hn ha ↦ ?_⟩, fun r lg d h ↦ ⟨h.1, key_true h.2⟩⟩
  by_cases e : r' = r
  · subst e; exact hs
  · exact hd.2.2.2 r' (fun hm ↦ (List.mem_cons.1 hm).elim (fun h' ↦ e (congrArg Prod.snd h')) hn)
      (fun a h ↦ List.mem_cons_of_mem _ (ha a h))

/-- **The pure step of an end, generic part**: the invariant after the end of `r` gives it before, on a state that
differs only in fields of `r`'s end. -/
theorem di_end (r : Ride.Rider) {lg : List LogE} {d d' : RSt} {q : β}
    (hkeep : ∀ r', ¬ DepP r' r → FrR Ti W r' d' = FrR Ti W r' d)
    (hstart : ∀ r', ¬ DepP r' r → drvStart r' d' = drvStart r' d)
    (hout : ∀ r', r' ≠ r → Out Ti W r' d' q → Out Ti W r' d q) (htied : Tied W d' q → Tied W d q)
    (h : DIr Ti W ((false, r) :: lg) d' q) : DIr Ti W lg d q := by
  obtain ⟨hg, ht, ho, hp⟩ := h
  have hjr : (true, r) ∈ lg := hg.2.2.1 rfl
  refine ⟨hg.1, htied ht, fun r' hr' ↦ ?_, fun r' hn ha ↦ ?_⟩
  · have hne : r' ≠ r := fun e ↦ hg.2.1 (e ▸ hr')
    exact hout r' hne (ho r' (List.mem_cons_of_mem _ hr'))
  · have hnd : ¬ DepP r' r := by
      unfold DepP
      rintro (e | hr | hr)
      · exact hn (e ▸ hjr)
      · exact hg.2.1 (ha r hr)
      · exact hn (good_false_true hg.1 (good_true_anc hg.1 hjr r' hr))
    have := hp r' (fun hm ↦ hn (by simpa using hm)) (fun a h ↦ List.mem_cons_of_mem _ (ha a h))
    rw [hstart r' hnd, hkeep r' hnd] at this
    exact this

/-- **The pure step of an end, the next rider**: after the end of `r`, a rider `r''` with ancestor `r` whose other
ancestors have ended has its start claim in the invariant. -/
theorem di_next {r r'' : Ride.Rider} {lg : List LogE} {d' : RSt} {q : β} (h : DIr Ti W ((false, r) :: lg) d' q)
    (hr : r ∈ ancestors r'') (ha : ∀ a ∈ ancestors r'', a ≠ r → (false, a) ∈ lg) :
    drvStart r'' d' = FrR Ti W r'' d' [] q := by
  refine h.2.2.2 r'' (fun hm ↦ ?_) (fun a hA ↦ ?_)
  · have hm' : (true, r'') ∈ lg := by simpa using hm
    exact h.1.2.1 (good_true_anc h.1.1 hm' r hr)
  · by_cases e : a = r
    · subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ha a hA e)

end DI

/-! ## Start values and outputs are kept by the other ends -/

theorem start_keep_zc (d : RSt) (pt v : List E2) (γ : E2) :
    ∀ r', ¬ DepP r' .zc → drvStart r' { d with rx := pt, abc := v, γ := γ } = drvStart r' d := by
  intro r' h; cases r' <;> first | exact absurd (by decide) h | rfl

theorem start_keep_wire (d : RSt) (pt vs rv : List E2) :
    ∀ r', ¬ DepP r' .wire → drvStart r' { d with ry := pt, vs := vs, rv := rv } = drvStart r' d := by
  intro r' h; cases r' <;> first | exact absurd (by decide) h | rfl

theorem start_keep_spL (r : Ride.Rider)
    (hr : r = .spL0 ∨ r = .spL1 ∨ r = .spL2 ∨ r = .spL3 ∨ r = .spL4 ∨ r = .spL5) (d : RSt) (c : KClaim E2) :
    ∀ r', ¬ DepP r' r → drvStart r' { d with cl := c } = drvStart r' d := by
  intro r' h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> cases r' <;> first | exact absurd (by decide) h | rfl

theorem start_keep_spEnd (d : RSt) (e : EndOut) :
    ∀ r', ¬ DepP r' .spEnd → drvStart r' { d with en := e } = drvStart r' d := by
  intro r' _; cases r' <;> rfl

theorem start_keep_spOut (d : RSt) (pt : List E2) (c : E2) :
    ∀ r', ¬ DepP r' .spOut → drvStart r' { d with ϱm := pt, cout := c } = drvStart r' d := by
  intro r' _; cases r' <;> rfl

theorem start_keep_link (d : RSt) (pt vals : List E2) (e : E2) :
    ∀ r', ¬ DepP r' .link → drvStart r' { d with lpt := pt, lfin := e, vals := vals } = drvStart r' d := by
  intro r' _; cases r' <;> rfl

section Outs

variable (Ti : Ty.TInst6) (W : WitR β) (q : β)

theorem out_keep_zc (d : RSt) (pt v : List E2) (γ : E2) :
    ∀ r', r' ≠ .zc → Out Ti W r' { d with rx := pt, abc := v, γ := γ } q → Out Ti W r' d q := by
  intro r' hne h; cases r' <;> first | exact absurd rfl hne | exact h

theorem out_keep_wire (d : RSt) (pt vs rv : List E2) :
    ∀ r', r' ≠ .wire → Out Ti W r' { d with ry := pt, vs := vs, rv := rv } q → Out Ti W r' d q := by
  intro r' hne h; cases r' <;> first | exact absurd rfl hne | exact h

theorem out_keep_spL (d : RSt) (c : KClaim E2) :
    ∀ r', Out Ti W r' { d with cl := c } q → Out Ti W r' d q := by
  intro r' h; cases r' <;> exact h

theorem out_keep_spEnd (d : RSt) (e : EndOut) :
    ∀ r', r' ≠ .spEnd → Out Ti W r' { d with en := e } q → Out Ti W r' d q := by
  intro r' hne h; cases r' <;> first | exact absurd rfl hne | exact h

theorem out_keep_spOut (d : RSt) (pt : List E2) (c : E2) :
    ∀ r', r' ≠ .spOut → Out Ti W r' { d with ϱm := pt, cout := c } q → Out Ti W r' d q := by
  intro r' hne h; cases r' <;> first | exact absurd rfl hne | exact h

theorem out_keep_link (d : RSt) (pt vals : List E2) (e : E2) :
    ∀ r', r' ≠ .link → Out Ti W r' { d with lpt := pt, lfin := e, vals := vals } q → Out Ti W r' d q := by
  intro r' hne h; cases r' <;> first | exact absurd rfl hne | exact h

end Outs

/-! ## The sponge layers' start claims give the previous layer's output -/

theorem frSpL_nil (W : WitR β) (k : ℕ) (d : RSt) (hd : KB.ClaimShapeG hS 2 d.cl) (q : β) :
    FrSpL W k d [] q = KB.FPG (KB.statesOfB (W.I q) (k + 1)) hS 2 d.cl.weights d.cl.point [] := by
  rw [FrSpL, if_pos hd.1, if_pos (by simp), RideS.eqPre_nil_right, one_mul]

/-- `spL(k+1)`'s start claim is `spL k`'s output: the claim is true of the states at depth `k + 1`. -/
theorem claimTrue_of_start (I : ℕ → ℕ → KeccakState) (k : ℕ) (hk : k + 1 < 6) (cl : KClaim E2)
    (hd : KB.ClaimShapeG hS 2 cl)
    (hs : cl.value + KB.iotaSB hS (k + 1) cl = KB.FPG (KB.statesOfB I (k + 1 + 1)) hS 2 cl.weights cl.point []) :
    KB.ClaimTrueG (KB.statesOfB I (k + 1)) hS 2 cl := by
  have h1 := KB.claimTrueB_of_iota (KB.statesOfB I (k + 1 + 1)) (k + 1) hS cl hd.1 hs
  unfold KB.ClaimTrueG at h1 ⊢
  rw [h1]
  exact KB.claimSumG_congr hS 2 (fun m x j hm hj ↦ (KB.statesOfB_round I hk m x j hm hj).symm) _ _

/-- `spEnd`'s start claim is `spL5`'s output, on the input column's states. -/
theorem claimTrue_of_spEnd (I : ℕ → ℕ → KeccakState) (col : ℕ → K) (hI : I = inState hS col) (cl : KClaim E2)
    (hd : KB.ClaimShapeG hS 2 cl) (hs : cl.value = KB.FsFB hS col cl []) :
    KB.ClaimTrueG (KB.statesOfB I 6) hS 2 cl := by
  rw [KB.ClaimTrueG, hs, KB.FsFB_nil hS col cl hd, hI]

/-! ## The wiring's end on a log where it cannot be good -/

variable {C : List Ev → Set β}

/-- The wiring's end program for any precondition: the result's form only (used when `r_x` is not yet set, where
the invariant after the end is false). -/
noncomputable def wireAny_spec (hst : Stable C) (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (d : RSt)
    (pt : List E2) (μ c : E2) (A : β → Prop) :
    Spec (drvEnd Ti pw acc .wire pt d >>= fun ed ↦ pure (c + μ * ed.1, ed.2)) (Doomed C A)
      (fun res _ ↦ ∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv }) εS 0 0 := by
  refine Spec.congr (p := e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (d.rx ++ pt) vs >>= fun _ ↦
      pure (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv }))
    (by simp only [drvEnd, endWire, bind_assoc, pure_bind]) ?_
  refine (e2ReadsSpec (T := 0) hst A zero_le 3).bind' fun vs ↦ ?_
  refine ((e2ReadsSpec (T := 0) hst A zero_le 3).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl).bind' fun rv ↦ ?_
  by_cases hrv : rv.length = 4
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hrv hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  refine (((Spec.dead (p := Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (d.rx ++ pt) vs) (Post := fun _ _ ↦ False)
      (εmax := εS) (L := 0) (T := 0)).orStable (M := fun _ ↦ True) (fun _ _ _ _ ↦ trivial) zero_le).mono
    (fun _ _ ↦ .inr trivial) (fun _ _ h ↦ h) le_rfl (max_le zero_le le_rfl) le_rfl).bind' fun _ ↦ ?_
  exact (Spec.ret (Post := fun (res : E2 × RSt) _ ↦
      ∃ vs rv, rv.length = 4 ∧ res.2 = { d with ry := pt, vs := vs, rv := rv })
    (c + μ * endWire Ti pw d pt vs rv, { d with ry := pt, vs := vs, rv := rv })).mono
    (fun _ _ ↦ ⟨vs, rv, hrv, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The ends of `drv` -/

open Classical in
/-- **The ends** of `drv`: `EndOKD` with the invariant `DIr`, the state invariant `SIr`, `DepP`. Hypotheses: the
typed instance is well formed, the incoming accumulator's shape, the words' `z̃(r_y)` split, and the sponge states are
the input column's (`I = inState 12 qk`, by `rfl` at the top). -/
theorem endOK [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (Ti : Ty.TInst6) (hTi : Ti.Ok)
    (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (hacc : acc.1.length = Ty.phiVarsE) (W : WitR β) (hz : MleZOk Ti pw W)
    (hWI : ∀ q, W.I q = inState hS (W.qk q)) :
    EndOKD (drv Ti pw acc) C (FrR Ti W) (DIr Ti W) SIr DepP εS 0 := by
  intro r lg pt d Wf μ c R hpt hsi
  obtain ⟨⟨hτ, hr, hv, hsl, hk, hcl⟩, hK⟩ := hsi
  cases r with
  | zc =>
    refine ⟨(zcEnd_spec hst hcard Ti hTi pw acc W d hτ pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨v, γ, he⟩, hd⟩
    dsimp only at he hd ⊢
    subst he
    refine ⟨⟨keep_zc Ti W d pt v γ, ⟨hτ, hr, hv, hsl, hk, hcl⟩, fun _ ↦ hpt,
      fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · exact di_next Ti W hdi (r'' := .wire) (by decide) (fun a hA hne ↦ absurd (anc_wire a hA) hne)
    · exact di_end Ti W .zc (keep_zc Ti W d pt v γ) (start_keep_zc d pt v γ) (out_keep_zc Ti W q d pt v γ)
        (fun h ↦ h) hdi
  | wire =>
    by_cases hrx : d.rx.length = Lvm.Typed.xVars
    · refine ⟨(wireEnd_spec hst Ti pw acc hacc W hz d hrx pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
        (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨⟨vs, rv, hrv, he⟩, hd⟩
      dsimp only at he hd ⊢
      subst he
      refine ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, hdi.2.2.1 .wire List.mem_cons_self, ?_, hR⟩⟩
      exact di_end Ti W .wire (keep_wire Ti W d pt vs rv) (start_keep_wire d pt vs rv)
        (out_keep_wire Ti W q d pt vs rv) (fun h ↦ h) hdi
    · have hng : ¬ Good ((false, Ride.Rider.wire) :: lg) := fun hg ↦
        hrx (hK.1 (good_true_anc hg.1 (hg.2.2.1 rfl) .zc (by decide)))
      refine ⟨(wireAny_spec hst Ti pw acc d pt μ c (fun q ↦ c = Wf q + μ * FrR Ti W .wire d pt q ∧
        DIr Ti W lg d q ∧ R q)).mono (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
      rintro ⟨x, d'⟩ h ⟨vs, rv, hrv, he⟩
      dsimp only at he ⊢
      subst he
      exact ⟨⟨keep_wire Ti W d pt vs rv, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
        fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun _ ↦ ⟨hpt, hrv⟩,
        fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
        fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
        fun q _ hq ↦ hng hq.2.1.1⟩
  | spL0 =>
    refine ⟨(spLEnd_spec hst hcard W 0 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL0 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spL1) (by decide) (fun a hA hne ↦ absurd (anc_spL1 a hA) hne)
      rw [show FrR Ti W .spL1 = FrSpL W 1 from rfl, frSpL_nil W 1 { d with cl := cl } hcl' q] at hs
      exact claimTrue_of_start (W.I q) 0 (by norm_num) _ hcl' hs
    · exact di_end Ti W .spL0 (keep_spL Ti W .spL0 (by simp) d cl) (start_keep_spL .spL0 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spL1 =>
    refine ⟨(spLEnd_spec hst hcard W 1 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL1 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spL2) (by decide) (fun a hA hne ↦
        good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL2 a hA hne))
      rw [show FrR Ti W .spL2 = FrSpL W 2 from rfl, frSpL_nil W 2 { d with cl := cl } hcl' q] at hs
      exact claimTrue_of_start (W.I q) 1 (by norm_num) _ hcl' hs
    · exact di_end Ti W .spL1 (keep_spL Ti W .spL1 (by simp) d cl) (start_keep_spL .spL1 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spL2 =>
    refine ⟨(spLEnd_spec hst hcard W 2 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL2 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spL3) (by decide) (fun a hA hne ↦
        good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL3 a hA hne))
      rw [show FrR Ti W .spL3 = FrSpL W 3 from rfl, frSpL_nil W 3 { d with cl := cl } hcl' q] at hs
      exact claimTrue_of_start (W.I q) 2 (by norm_num) _ hcl' hs
    · exact di_end Ti W .spL2 (keep_spL Ti W .spL2 (by simp) d cl) (start_keep_spL .spL2 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spL3 =>
    refine ⟨(spLEnd_spec hst hcard W 3 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL3 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spL4) (by decide) (fun a hA hne ↦
        good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL4 a hA hne))
      rw [show FrR Ti W .spL4 = FrSpL W 4 from rfl, frSpL_nil W 4 { d with cl := cl } hcl' q] at hs
      exact claimTrue_of_start (W.I q) 3 (by norm_num) _ hcl' hs
    · exact di_end Ti W .spL3 (keep_spL Ti W .spL3 (by simp) d cl) (start_keep_spL .spL3 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spL4 =>
    refine ⟨(spLEnd_spec hst hcard W 4 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL4 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spL5) (by decide) (fun a hA hne ↦
        good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spL5 a hA hne))
      rw [show FrR Ti W .spL5 = FrSpL W 5 from rfl, frSpL_nil W 5 { d with cl := cl } hcl' q] at hs
      exact claimTrue_of_start (W.I q) 4 (by norm_num) _ hcl' hs
    · exact di_end Ti W .spL4 (keep_spL Ti W .spL4 (by simp) d cl) (start_keep_spL .spL4 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spL5 =>
    refine ⟨(spLEnd_spec hst hcard W 5 d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cl, he⟩, hcl', hd⟩
    dsimp only at he hcl' hd ⊢
    subst he
    refine ⟨⟨keep_spL Ti W .spL5 (by simp) d cl, ⟨hτ, hr, hv, hsl, hk, hcl'⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, ?_, ?_, hR⟩⟩
    · have hs := di_next Ti W hdi (r'' := .spEnd) (by decide) (fun a hA hne ↦
        good_true_anc hdi.1.1 (hdi.1.2.2.1 rfl) a (anc_spEnd a hA hne))
      exact claimTrue_of_spEnd (W.I q) (W.qk q) (hWI q) _ hcl' hs
    · exact di_end Ti W .spL5 (keep_spL Ti W .spL5 (by simp) d cl) (start_keep_spL .spL5 (by simp) d cl)
        (fun r' _ h ↦ out_keep_spL Ti W q d cl r' h) (fun h ↦ h) hdi
  | spEnd =>
    refine ⟨(spEndEnd_spec hst Ti pw acc W d hcl pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨s, hs, he⟩, hd⟩
    dsimp only at he hd ⊢
    subst he
    have hpt8 : pt.length = 8 := hpt
    refine ⟨⟨keep_spEnd Ti W d ⟨pt, d.cl.point.take hS ++ pt, s⟩, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun _ ↦ ⟨hpt8, by
        show (d.cl.point.take hS ++ pt).length = hS + 8
        simp only [List.length_append, List.length_take, hcl.1, hpt8] <;> omega, hs⟩,
      fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, hdi.2.2.1 .spEnd List.mem_cons_self, ?_, hR⟩⟩
    exact di_end Ti W .spEnd (keep_spEnd Ti W d ⟨pt, d.cl.point.take hS ++ pt, s⟩) (start_keep_spEnd d ⟨pt, d.cl.point.take hS ++ pt, s⟩)
      (out_keep_spEnd Ti W q d ⟨pt, d.cl.point.take hS ++ pt, s⟩)
      (fun h ↦ h) hdi
  | spOut =>
    refine ⟨(spOutEnd_spec hst Ti pw acc W d hr pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨cout, he⟩, hd⟩
    dsimp only at he hd ⊢
    subst he
    refine ⟨⟨keep_spOut Ti W d pt cout, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun _ ↦ hpt, fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.2 (mem_of_false_cons h (by decide))⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, hdi.2.2.1 .spOut List.mem_cons_self, ?_, hR⟩⟩
    exact di_end Ti W .spOut (keep_spOut Ti W d pt cout) (start_keep_spOut d pt cout)
      (out_keep_spOut Ti W q d pt cout) (fun h ↦ h) hdi
  | link =>
    refine ⟨(linkEnd_spec hst Ti pw acc W d hk pt hpt Wf μ c (fun q ↦ DIr Ti W lg d q ∧ R q)).mono
      (fun _ hd ↦ hd) ?_ le_rfl le_rfl le_rfl⟩
    rintro ⟨x, d'⟩ h ⟨⟨vals, he⟩, hd⟩
    dsimp only at he hd ⊢
    subst he
    refine ⟨⟨keep_link Ti W d pt vals _, ⟨hτ, hr, hv, hsl, hk, hcl⟩,
      fun h ↦ hK.1 (mem_of_false_cons h (by decide)), fun h ↦ hK.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.1 (mem_of_false_cons h (by decide)),
      fun h ↦ hK.2.2.2.1 (mem_of_false_cons h (by decide)), fun _ ↦ hpt⟩,
      hd.mono fun q ⟨h1, hdi, hR⟩ ↦ ⟨h1, hdi.2.2.1 .link List.mem_cons_self, ?_, hR⟩⟩
    exact di_end Ti W .link (keep_link Ti W d pt vals _) (start_keep_link d pt vals _)
      (out_keep_link Ti W q d pt vals _) (fun h ↦ h) hdi

/-! ## The final log -/

/-! ## The preamble (`hPre` of `treeSpecR`) -/

theorem errG_tau : ((1 : ℕ) : ℝ≥0∞) * errG Ty.gTau 1 + 0 ≤ εS := by
  have h := errG_le_εS (c := 1) (g := Ty.gTau) (by unfold grpEps epsS; norm_num)
  simpa using h

/-- `spL0`'s start claim: the first claim is true of the output states. -/
theorem claimTrue_of_start0 (I : ℕ → ℕ → KeccakState) (cl : KClaim E2) (hd : KB.ClaimShapeG hS 2 cl)
    (hs : cl.value + KB.iotaSB hS 0 cl = KB.FPG (KB.statesOfB I (0 + 1)) hS 2 cl.weights cl.point []) :
    KB.ClaimTrueG (KB.statesOfB I 0) hS 2 cl := by
  have h1 := KB.claimTrueB_of_iota (KB.statesOfB I (0 + 1)) 0 hS cl hd.1 hs
  unfold KB.ClaimTrueG at h1 ⊢
  rw [h1]
  exact KB.claimSumG_congr hS 2 (fun m x j hm hj ↦ (KB.statesOfB_round I (by norm_num) m x j hm hj).symm) _ _

/-- `spOut`'s start claim: the committed value is the lanes' opening (`OpenTrueB` on the input column's states). -/
theorem openTrue_of_start (col : ℕ → K) (r seg lanes : List E2) (c : E2)
    (hs : c = KB.FmFB hS col r seg lanes []) : KB.OpenTrueB hS (inState hS col) r seg lanes c := by
  rw [KB.OpenTrueB, hs, KB.FmFB_nil]
  refine Finset.sum_congr rfl fun m hm ↦ congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl ↦ ?_)
  rw [show (fun x ↦ col (x + 2 ^ hS * (25 * (m + 1) + l))) =
    (fun x ↦ LeanVM.Protocol.KeccakGkr.laneWord (inState hS col (m + 1) x) l) from
      funext fun x ↦ (LeanVM.Protocol.KeccakGkr.laneWord_inState hS col (m + 1) x (Finset.mem_range.1 hl)).symm]

/-- `zc`'s start claim: the zerocheck's relation on the cube at `τ`. -/
theorem zeroOn_of_startZc (Ti : Ty.TInst6) (z : ℕ → Lvm.FK) (τ : List E2) (hτl : τ.length = Lvm.Typed.xVars)
    (h : (0 : E2) = eqCubeSumF τ Lvm.Typed.xVars (Ty.zeroGE Ti.Q Ti.lay z) []) :
    ZeroOnF (Ty.deltaZE Ti.Q Ti.lay z) τ Lvm.Typed.xVars := fun v hv ↦ by
  rw [hτl, Nat.sub_self, pow_zero, Nat.lt_one_iff] at hv
  rw [hv, ← Ty.zeroGE_cube Ti.Q Ti.lay z hτl]
  exact h.symm

/-- `link`'s start claim gives the link's zero test on its draws. -/
theorem ks_zero_start (W : WitR β) {kchal : List E2} (hkl : kchal.length = hS + 5) (q : β)
    (h : (0 : E2) = FksF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q) (kchal.drop hS) (kchal.take hS) []) :
    ZeroOnF (ksDeltaF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q)) kchal (hS + 5) :=
  ks_zero_of_claimF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q)
    (fun h ↦ by have := (SP.contRows6_bounds 0 h).1; omega) (fun i hi ↦ (SP.contRows6_bounds i hi).2) hkl h

section Pre

variable (Ti : Ty.TInst6) (W : WitR β)

/-- **The riders' good relation** at the start: the typed zerocheck's relation, the sponge caller's (valid region,
output relation), the link's. -/
def GRide (q : β) : Prop :=
  ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (W.z q)) [] Lvm.Typed.xVars ∧
    (KB.RegionValidB hS (W.qk q) ∧ Lvm.KG.OutRel hS 25 (W.qk q) (fun l x ↦ W.Y q x l)) ∧
    SpongeLink hS SP.contRows6 (W.ks q) (W.Y q) (ksMsg (ksSplitN hS 10) (W.M q) (W.X q))

/-- The invariant at the empty log: the tied lanes and the start claims of `zc`, `spL0`, `spOut`, `link`. -/
theorem di_nil {d : RSt} {q : β} (h : DIr Ti W [] d q) :
    Tied W d q ∧ drvStart .zc d = FrR Ti W .zc d [] q ∧ drvStart .spL0 d = FrR Ti W .spL0 d [] q ∧
      drvStart .spOut d = FrR Ti W .spOut d [] q ∧ drvStart .link d = FrR Ti W .link d [] q :=
  ⟨h.2.1, h.2.2.2 _ (by simp) (by decide), h.2.2.2 _ (by simp) (by decide), h.2.2.2 _ (by simp) (by decide),
    h.2.2.2 _ (by simp) (by decide)⟩

variable {C : List Ev → Set β}

open Classical in
/-- **The riders' preamble**: from doom of `X ∧ GRide` to doom of `X ∧ DIr []` at the preamble's state, with the
state invariant at the empty log outside. Escapes: `τ` (zerocheck), `r` (sponge caller), `sl` (core head), `kchal`
(link); the reads `v`, `c_st` carry. Needs the sponge states and the middle column to be the input column's. -/
noncomputable def preSpec [Finite β] (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (hWI : ∀ q, W.I q = inState hS (W.qk q)) (hWc : ∀ q, W.col q = W.qk q) (X : β → Prop) :
    Spec drvPre (Doomed C (fun q ↦ X q ∧ GRide Ti W q))
      (fun d h ↦ SIr [] d ∧ Doomed C (fun q ↦ X q ∧ DIr Ti W [] d q) h) εS 0 0 := by
  let Glk : β → Prop := fun q ↦ SpongeLink hS SP.contRows6 (W.ks q) (W.Y q) (ksMsg (ksSplitN hS 10) (W.M q) (W.X q))
  let Zt : List E2 → β → Prop := fun τ q ↦ ZeroOnF (Ty.deltaZE Ti.Q Ti.lay (W.z q)) τ Lvm.Typed.xVars
  let Tied' : List E2 → List E2 → β → Prop := fun r v q ↦ ∀ l < 25, stepMleK hS r (fun x ↦ W.Y q x l) = v.getD l 0
  -- τ
  refine ((zeroSpecE2 (T := 0) hst hcard (g := Ty.gTau) (by norm_num) (fun q ↦ Ty.deltaZE Ti.Q Ti.lay (W.z q))
      (fun q ↦ X q ∧ (KB.RegionValidB hS (W.qk q) ∧ Lvm.KG.OutRel hS 25 (W.qk q) (fun l x ↦ W.Y q x l)) ∧ Glk q)
      (n := Lvm.Typed.xVars) (m := Lvm.Typed.xVars - 1) (by norm_num) errG_tau).mono
    (fun _ hd ↦ hd.mono fun q ⟨hz, hX, hsp, hlk⟩ ↦ ⟨hX, hz, hsp, hlk⟩) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl).bind' fun τ ↦ ?_
  by_cases hτl : τ.length = Lvm.Typed.xVars
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hτl hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  -- r
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ KB.callDeltaB hS 25 (W.qk q) (fun l x ↦ W.Y q x l)) (fun q ↦ X q ∧ Zt τ q ∧ Glk q)
      (n := hS + 8) (m := hS - 1) (by norm_num) errG_c1).mono
    (fun _ hp ↦ hp.2.mono fun q ⟨hz, hX, hτ', hlk⟩ ↦
      ⟨hτ', hX, KB.valid_of_callDeltaB_zero hS 25 (W.qk q) (fun l x ↦ W.Y q x l) (by norm_num) hz, hlk⟩) (fun _ _ h ↦ h) le_rfl le_rfl
    le_rfl).bind' fun r ↦ ?_
  by_cases hrl : r.length = hS
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hrl hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  -- v
  refine ((e2ReadsSpec (T := 0) hst (fun q ↦ ZeroOnF (KB.callDeltaB hS 25 (W.qk q) (fun l x ↦ W.Y q x l)) r (hS + 8) ∧
      X q ∧ Zt τ q ∧ Glk q) zero_le 24).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
    fun v ↦ ?_
  by_cases hvl : v.length = 25
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hvl hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  -- sl
  let δs : β → ℕ → E2 := fun q ↦ KB.startDeltaB hS (inState hS (W.qk q)) r v
  refine ((gPointSpec (T := 0) hst hcard (g := KB.gSegB) (by norm_num) 6
      (ZeroAliveF δs (fun q ↦ Tied' r v q ∧ X q ∧ Zt τ q ∧ Glk q) 7) (errG 0 1)
      (fun acc q hq ↦ zeroAliveG_escape (g := 0) (by norm_num) δs _ 7 acc q hq)
      εS_lt_one (grp_le (by unfold grpEps epsS; norm_num))).mono
    (fun _ hp ↦ Doomed.mono hp.2 fun q ⟨_, hz, ht, hX, hτ', hlk⟩ ↦ by
      obtain ⟨h1, h2⟩ := KB.claims_of_zeroOnB hS (inState hS (W.qk q)) r v hz
      exact ⟨KB.callDeltaB_zeroOn hS 25 (W.qk q) (fun l x ↦ W.Y q x l) hrl (by norm_num) h1 h2 ht, hX, hτ', hlk⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦ ?_
  by_cases hsll : sl.length = 7
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hsll hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  -- c_st
  refine ((e2ReadSpec (T := 0) hst (ZeroAliveF δs (fun q ↦ Tied' r v q ∧ X q ∧ Zt τ q ∧ Glk q) 7 sl) zero_le).mono
    (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cst ↦ ?_
  -- kchal
  refine ((zeroSpecE2 (T := 0) hst hcard (g := gC1) (by norm_num)
      (fun q ↦ ksDeltaF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q))
      (fun q ↦ (sl.length ≤ 7 ∧ ZeroOnF (δs q) sl 7) ∧ Tied' r v q ∧ X q ∧ Zt τ q)
      (n := hS + 5) (m := hS + 4) le_rfl errG_c1).mono
    (fun _ hp ↦ hp.mono fun q ⟨hz, ⟨hl, hzs⟩, ht, hX, hτ'⟩ ↦ ⟨hl, hzs, ht, hX, hτ', spongeLink_of_zeroF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q) hz⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kchal ↦ ?_
  by_cases hkl : kchal.length = hS + 5
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hkl hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hs3 : (sl.take 2).length = 2 := by simp [hsll]
  have hl5 : (sl.drop 2).length = 5 := by simp [hsll]
  have hcl := KB.firstClaimB_shape (lanesPt := sl.drop 2) (output := v) cst hrl hs3
  exact (Spec.ret (Post := fun (d : RSt) h ↦ SIr [] d ∧ Doomed C (fun q ↦ X q ∧ DIr Ti W [] d q) h)
    { τ := τ, r := r, v := v, sl := sl, cst := cst, kchal := kchal,
      cl := KB.firstClaimB r (sl.take 2) (sl.drop 2) v cst }).mono
    (fun _ (hp : kchal.length = hS + 4 + 1 ∧ _) ↦ ⟨⟨⟨hτl, hrl, hvl, hsll, hkl, hcl⟩, fun h ↦ by simp at h, fun h ↦ by simp at h,
        fun h ↦ by simp at h, fun h ↦ by simp at h, fun h ↦ by simp at h⟩,
      hp.2.mono fun q ⟨hX, hdi⟩ ↦ by
        obtain ⟨ht, hzc, hs0, hso, hlk⟩ := di_nil Ti W hdi
        refine ⟨ks_zero_start W hkl q hlk, ⟨by omega, ?_⟩, ht, hX, ?_⟩
        · have hs0' := hs0.trans (frSpL_nil W 0 _ (by exact hcl) q)
          have htrue := claimTrue_of_start0 (W.I q) _ hcl hs0'
          rw [hWI q] at htrue
          have hopen := openTrue_of_start (W.qk q) r (sl.take 2) (sl.drop 2) cst (by
            rw [← hWc q]; exact hso)
          have := KB.zeroOn_of_firstB hS (inState hS (W.qk q)) hrl hs3 hl5 hvl cst hopen htrue
          rwa [List.take_append_drop] at this
        · exact zeroOn_of_startZc Ti (W.z q) τ hτl (by
            have h0 : (0 : E2) = (if τ.length = Lvm.Typed.xVars then RideS.eqPlain τ (fun q acc ↦
              eqCubeSumF τ Lvm.Typed.xVars (Ty.zeroGE Ti.Q Ti.lay (W.z q)) acc) q [] else 0) := hzc
            rw [if_pos hτl, RideS.eqPlain_nil] at h0
            exact h0)⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Pre

/-! ## The final step -/

/-- The final step on any well-formed log where every rider has joined and ended. -/
theorem di_final_of (Ti : Ty.TInst6) (W : WitR β) (lg : List LogE) (hg : Good lg)
    (hall : ∀ r : Ride.Rider, (true, r) ∈ lg) {d : RSt} {q : β} (ht : Tied W d q)
    (hw : RegsZ Ti (W.z q) d.ry d.rv) (hsE : SlicesTrue6 (hS + 8) (W.qk q) d.en.pt d.en.s)
    (hsO : stepMleK (hS + 8) (d.r ++ d.ϱm) (W.col q) = d.cout)
    (hlk : KsClaimsE2 hS 10 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) d.lpt d.vals) :
    DIr Ti W lg d q := by
  refine ⟨hg, ht, fun r _ ↦ ?_, fun r hn _ ↦ absurd (hall r) hn⟩
  cases r
  exacts [trivial, hw, trivial, trivial, trivial, trivial, trivial, trivial, hsE, hsO, hlk]

#print axioms joinOK
#print axioms endOK
#print axioms preSpec

end Lvm6.K.RideP
