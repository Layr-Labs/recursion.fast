-- New for M-c3d (C7 stage 2, package 3, E-assembly item 1, first part): the riders' families for the real driver
-- `drv` (each sub-chain's sumcheck summand, read off the driver state and the candidate), each plain and at most
-- cubic over the rider's rounds (`hFr` of `Lvm6RideAsmP2.treeSpecR`), and the keep facts of the ends.
import Lvm6RideAsmP2
import Lvm6SpPhase

/-!
# The riders' families (E-assembly, item 1: `hFr` and the keep facts)

The candidate's data the families read is bundled in `WitR β` (the typed words, the sponge's states, the input
column of the sponge's end, the middle column, the link's columns). Each family is the one the sub-chain's own
sumcheck uses today:

* `zc`: `eqPlain τ (eqCubeSumF τ 20 zeroGE)` (`zeroSpecE`'s, equality mode at `τ`, in plain form; degree 3);
* `wire`: `tCubeSumF 21 (wireGE γ r_x)` (`wireSpecE`'s, degree 2);
* `spL k`: the pack rounds' `eqPre(point, x)·FPG` for the first 14 challenges, then `eqPre(point, x_{<14})·FXG` over
  the 11 position rounds (`layerSpecMulti`'s two families, glued at `FPG_full`/`FXG_nil`; degree 3);
* `spEnd`: `FsFB` (degree 2), `spOut`: `FmFB` (degree 2), `link`: `FksF` (degree 2).

A family whose shape guard fails (a wrong-length `τ` or claim point) is `0`: the driver invariant carries the shape
facts, so such states are doomed anyway.

* **`hFrR`**: every family is plain of degree 3 over `r.len` rounds (`PlainFamilyF`), for every driver state.
* **The keep facts** (`keep_zc` … `keep_link`): an end changes only the families of the riders that depend on it
  (`DepP`), the plain part of `EndOKD`.
-/

set_option autoImplicit false

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm.E2T Lvm6.KPack
open Finset

/-- The candidate's data the riders' families read. -/
structure WitR (β : Type) where
  /-- The typed words (`zE Ti L pw` of the candidate's columns). -/
  z : β → ℕ → Lvm.FK
  /-- The sponge's states (instance, segment). -/
  I : β → ℕ → ℕ → KeccakState
  /-- The sponge input end's column. -/
  qk : β → ℕ → K
  /-- The middle chain's column. -/
  col : β → ℕ → K
  /-- The link's columns. -/
  ks : β → ℕ → K
  Y : β → ℕ → ℕ → K
  M : β → ℕ → ℕ → K
  X : β → ℕ → ℕ → K

variable {β : Type}

/-! ## Plain-family tools -/

theorem plain_zero (d N : ℕ) : PlainFamilyF (fun (_ : β) (_ : List E2) ↦ (0 : E2)) d N :=
  fun _ _ _ ↦ ⟨PolyLEF.const d 0, by simp⟩

/-- **Gluing an equality-mode family (first `n` rounds) to plain families (next `m` rounds)**: the rider family
`eqPre r x·Fe x` for `|x| ≤ n`, then `eqPre r x_{<n}·Fx x_{<n} x_{≥n}`, is plain of degree 3 over `n + m` rounds. -/
theorem plain_glue {Fe : β → List E2 → E2} {Fx : List E2 → β → List E2 → E2} {r : List E2} {n m : ℕ}
    (hr : r.length = n) (he : EqFamilyF Fe r 2) (hx : ∀ c, PlainFamilyF (Fx c) 3 m)
    (hj : ∀ q c, c.length = n → Fe q c = Fx c q []) :
    PlainFamilyF (fun q l ↦ if l.length ≤ n then RideS.eqPre r l * Fe q l
      else RideS.eqPre r (l.take n) * Fx (l.take n) q (l.drop n)) 3 (n + m) := by
  intro q acc hacc
  have hP := RideS.eq_toPlain he
  rcases lt_trichotomy acc.length n with hlt | heq | hgt
  · obtain ⟨h1, h2⟩ := hP q acc (by rw [hr]; exact hlt)
    have hs : ∀ x : E2, (acc ++ [x]).length ≤ n := fun x ↦ by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨h1.congr fun x ↦ ?_, ?_⟩
    · simp only [if_pos (hs x), RideS.eqPlain]
    · simp only [if_pos hlt.le, if_pos (hs 0), if_pos (hs 1)]; exact h2
  · have hm : 0 < m := by omega
    have hn : ∀ x : E2, ¬ (acc ++ [x]).length ≤ n := fun x ↦ by
      rw [List.length_append, List.length_singleton]; omega
    have ht : ∀ x : E2, (acc ++ [x]).take n = acc := fun x ↦ by
      rw [List.take_append_of_le_length heq.ge, List.take_of_length_le heq.le]
    have hd : ∀ x : E2, (acc ++ [x]).drop n = [x] := fun x ↦ by
      rw [List.drop_append_of_le_length heq.ge, List.drop_eq_nil_of_le heq.le, List.nil_append]
    obtain ⟨h1, h2⟩ := hx acc q [] (by simpa using hm)
    refine ⟨(h1.const_mul (RideS.eqPre r acc)).congr fun x ↦ ?_, ?_⟩
    · simp only [if_neg (hn x), ht, hd, List.nil_append]
    · simp only [if_pos heq.le, if_neg (hn 0), if_neg (hn 1), ht, hd]
      rw [hj q acc heq, h2, List.nil_append, List.nil_append, mul_add]
  · have hn : ∀ x : E2, ¬ (acc ++ [x]).length ≤ n := fun x ↦ by
      rw [List.length_append, List.length_singleton]; omega
    have ht : ∀ x : E2, (acc ++ [x]).take n = acc.take n := fun x ↦
      List.take_append_of_le_length hgt.le
    have hd : ∀ x : E2, (acc ++ [x]).drop n = acc.drop n ++ [x] := fun x ↦
      List.drop_append_of_le_length hgt.le
    obtain ⟨h1, h2⟩ := hx (acc.take n) q (acc.drop n) (by rw [List.length_drop]; omega)
    refine ⟨(h1.const_mul (RideS.eqPre r (acc.take n))).congr fun x ↦ ?_, ?_⟩
    · simp only [if_neg (hn x), ht, hd]
    · simp only [if_neg (not_le.2 hgt), if_neg (hn 0), if_neg (hn 1), ht, hd]
      rw [h2, mul_add]

/-! ## The families -/

section Fam

variable (Ti : Ty.TInst6) (W : WitR β)

/-- `zc`: the zerocheck's equality cube sum at `τ`, in plain form. -/
noncomputable def FrZc (d : RSt) (l : List E2) (q : β) : E2 :=
  if d.τ.length = Lvm.Typed.xVars then
    RideS.eqPlain d.τ (fun q acc ↦ eqCubeSumF d.τ Lvm.Typed.xVars (Ty.zeroGE Ti.Q Ti.lay (W.z q)) acc) q l
  else 0

/-- `wire`: the wiring's cube sum at `γ`, `r_x`. -/
noncomputable def FrWire (d : RSt) (l : List E2) (q : β) : E2 :=
  tCubeSumF Lvm.Typed.yVars (Ty.wireGE Ti.Q Ti.lay (W.z q) d.γ d.rx) l

/-- A sponge layer `k`: the pack rounds' family (equality mode at the claim's point), then the position rounds'. -/
noncomputable def FrSpL (k : ℕ) (d : RSt) (l : List E2) (q : β) : E2 :=
  if d.cl.point.length = hS + 2 then
    (if l.length ≤ hS + 2 then
      RideS.eqPre d.cl.point l * KB.FPG (KB.statesOfB (W.I q) (k + 1)) hS 2 d.cl.weights d.cl.point l
    else RideS.eqPre d.cl.point (l.take (hS + 2)) *
      KB.FXG (KB.statesOfB (W.I q) (k + 1)) hS 2 d.cl.weights (l.take (hS + 2)) 1 (l.drop (hS + 2)))
  else 0

/-- `spEnd`: the sponge input end's slot rounds. -/
noncomputable def FrSpEnd (d : RSt) (l : List E2) (q : β) : E2 := KB.FsFB hS (W.qk q) d.cl l

/-- `spOut`: the middle chain's opening rounds. -/
noncomputable def FrSpOut (d : RSt) (l : List E2) (q : β) : E2 :=
  KB.FmFB hS (W.col q) d.r (d.sl.take 2) (d.sl.drop 2) l

/-- `link`: the link's rounds. -/
noncomputable def FrLink (d : RSt) (l : List E2) (q : β) : E2 :=
  FksF hS 10 SP.contRows6 (W.ks q) (W.Y q) (W.M q) (W.X q) (d.kchal.drop hS) (d.kchal.take hS) l

/-- **The riders' families** for `drv`. -/
noncomputable def FrR : Ride.Rider → RSt → List E2 → β → E2
  | .zc => FrZc Ti W
  | .wire => FrWire Ti W
  | .spL0 => FrSpL W 0
  | .spL1 => FrSpL W 1
  | .spL2 => FrSpL W 2
  | .spL3 => FrSpL W 3
  | .spL4 => FrSpL W 4
  | .spL5 => FrSpL W 5
  | .spEnd => FrSpEnd W
  | .spOut => FrSpOut W
  | .link => FrLink W

theorem plain_zc (d : RSt) : PlainFamilyF (fun q l ↦ FrZc Ti W d l q) 3 20 := by
  by_cases h : d.τ.length = Lvm.Typed.xVars
  · have hp := RideS.eq_toPlain (eqCubeSumF_eqFamily d.τ Lvm.Typed.xVars 2 h _
      fun q pre post ↦ Ty.polyLEF_zeroGE Ti.Q Ti.lay (W.z q) pre post)
    rw [h] at hp
    intro q acc hacc
    simp only [FrZc, if_pos h]
    exact hp q acc hacc
  · intro q acc hacc
    simp only [FrZc, if_neg h]
    exact plain_zero (β := β) 3 20 q acc hacc

theorem plain_wire (d : RSt) : PlainFamilyF (fun q l ↦ FrWire Ti W d l q) 3 21 :=
  RideS.plain_mono (tCubeSumF_plainFamily Lvm.Typed.yVars 2 _ fun q pre post ↦
    Ty.polyLEF_wireGE Ti.Q Ti.lay (W.z q) d.γ d.rx pre post) (by norm_num)

theorem plain_spL (k : ℕ) (d : RSt) : PlainFamilyF (fun q l ↦ FrSpL W k d l q) 3 25 := by
  by_cases h : d.cl.point.length = hS + 2
  · have hg := plain_glue (n := hS + 2) (m := 11) h
      (KB.FPG_eqFamily hS 2 d.cl.weights (fun q ↦ KB.statesOfB (W.I q) (k + 1)) d.cl.point h)
      (fun c ↦ KB.FXG_plainFamily hS 2 d.cl.weights (fun q ↦ KB.statesOfB (W.I q) (k + 1)) c 1)
      (fun q c hc ↦ by
        beta_reduce
        rw [KB.FPG_full _ _ _ _ _ _ h hc, KB.FXG_nil, one_mul])
    intro q acc hacc
    simp only [FrSpL, if_pos h]
    exact hg q acc hacc
  · intro q acc hacc
    simp only [FrSpL, if_neg h]
    exact plain_zero (β := β) 3 25 q acc hacc

theorem plain_spEnd (d : RSt) : PlainFamilyF (fun q l ↦ FrSpEnd W d l q) 3 8 :=
  RideS.plain_mono (KB.FsFB_plain hS W.qk d.cl) (by norm_num)

theorem plain_spOut (d : RSt) : PlainFamilyF (fun q l ↦ FrSpOut W d l q) 3 8 :=
  RideS.plain_mono (KB.FmFB_plain hS W.col d.r (d.sl.take 2) (d.sl.drop 2)) (by norm_num)

theorem plain_link (d : RSt) : PlainFamilyF (fun q l ↦ FrLink W d l q) 3 12 :=
  RideS.plain_mono (FksF_plain hS 10 SP.contRows6 (d.kchal.drop hS) W.ks W.Y W.M W.X (d.kchal.take hS))
    (by norm_num)

/-- **`hFr` for the real driver**: every rider's family is plain and at most cubic over its rounds. -/
theorem hFrR : ∀ r d, PlainFamilyF (fun q l ↦ FrR Ti W r d l q) 3 r.len
  | .zc, d => plain_zc Ti W d
  | .wire, d => plain_wire Ti W d
  | .spL0, d => plain_spL W 0 d
  | .spL1, d => plain_spL W 1 d
  | .spL2, d => plain_spL W 2 d
  | .spL3, d => plain_spL W 3 d
  | .spL4, d => plain_spL W 4 d
  | .spL5, d => plain_spL W 5 d
  | .spEnd, d => plain_spEnd W d
  | .spOut, d => plain_spOut W d
  | .link, d => plain_link W d

/-! ## The keep facts: what each end writes, and who reads it -/

theorem FrZc_congr {d d' : RSt} (h : d'.τ = d.τ) : FrZc Ti W d' = FrZc Ti W d := by
  funext l q; simp only [FrZc, h]

theorem FrWire_congr {d d' : RSt} (h1 : d'.γ = d.γ) (h2 : d'.rx = d.rx) : FrWire Ti W d' = FrWire Ti W d := by
  funext l q; simp only [FrWire, h1, h2]

theorem FrSpL_congr (k : ℕ) {d d' : RSt} (h : d'.cl = d.cl) : FrSpL W k d' = FrSpL W k d := by
  funext l q; simp only [FrSpL, h]

theorem FrSpEnd_congr {d d' : RSt} (h : d'.cl = d.cl) : FrSpEnd W d' = FrSpEnd W d := by
  funext l q; simp only [FrSpEnd, h]

theorem FrSpOut_congr {d d' : RSt} (h1 : d'.r = d.r) (h2 : d'.sl = d.sl) : FrSpOut W d' = FrSpOut W d := by
  funext l q; simp only [FrSpOut, h1, h2]

theorem FrLink_congr {d d' : RSt} (h : d'.kchal = d.kchal) : FrLink W d' = FrLink W d := by
  funext l q; simp only [FrLink, h]

/-- A family is unchanged when the fields it reads are. -/
theorem FrR_congr (r' : Ride.Rider) {d d' : RSt} (hz : r' = .zc → d'.τ = d.τ)
    (hw : r' = .wire → d'.γ = d.γ ∧ d'.rx = d.rx) (h0 : r' = .spL0 → d'.cl = d.cl)
    (h1 : r' = .spL1 → d'.cl = d.cl) (h2 : r' = .spL2 → d'.cl = d.cl) (h3 : r' = .spL3 → d'.cl = d.cl)
    (h4 : r' = .spL4 → d'.cl = d.cl) (h5 : r' = .spL5 → d'.cl = d.cl) (he : r' = .spEnd → d'.cl = d.cl)
    (ho : r' = .spOut → d'.r = d.r ∧ d'.sl = d.sl) (hk : r' = .link → d'.kchal = d.kchal) :
    FrR Ti W r' d' = FrR Ti W r' d := by
  cases r'
  · exact FrZc_congr Ti W (hz rfl)
  · exact FrWire_congr Ti W (hw rfl).1 (hw rfl).2
  · exact FrSpL_congr W 0 (h0 rfl)
  · exact FrSpL_congr W 1 (h1 rfl)
  · exact FrSpL_congr W 2 (h2 rfl)
  · exact FrSpL_congr W 3 (h3 rfl)
  · exact FrSpL_congr W 4 (h4 rfl)
  · exact FrSpL_congr W 5 (h5 rfl)
  · exact FrSpEnd_congr W (he rfl)
  · exact FrSpOut_congr W (ho rfl).1 (ho rfl).2
  · exact FrLink_congr W (hk rfl)

theorem keep_zc (d : RSt) (pt v : List E2) (γ : E2) :
    ∀ r', ¬ DepP r' .zc → FrR Ti W r' { d with rx := pt, abc := v, γ := γ } = FrR Ti W r' d := by
  intro r' h
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;>
    first | rfl | exact ⟨rfl, rfl⟩ | exact absurd (by decide) h

theorem keep_wire (d : RSt) (pt vs rv : List E2) :
    ∀ r', ¬ DepP r' .wire → FrR Ti W r' { d with ry := pt, vs := vs, rv := rv } = FrR Ti W r' d := by
  intro r' h
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;>
    first | rfl | exact ⟨rfl, rfl⟩ | exact absurd (by decide) h

theorem keep_spL (r : Ride.Rider) (hr : r = .spL0 ∨ r = .spL1 ∨ r = .spL2 ∨ r = .spL3 ∨ r = .spL4 ∨ r = .spL5) (d : RSt) (c : KClaim E2) :
    ∀ r', ¬ DepP r' r → FrR Ti W r' { d with cl := c } = FrR Ti W r' d := by
  intro r' h
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;>
    first | rfl | exact ⟨rfl, rfl⟩ | exact absurd (by decide) h

theorem keep_spEnd (d : RSt) (e : EndOut) :
    ∀ r', ¬ DepP r' .spEnd → FrR Ti W r' { d with en := e } = FrR Ti W r' d := by
  intro r' _
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;> first | rfl | exact ⟨rfl, rfl⟩

theorem keep_spOut (d : RSt) (pt : List E2) (c : E2) :
    ∀ r', ¬ DepP r' .spOut → FrR Ti W r' { d with ϱm := pt, cout := c } = FrR Ti W r' d := by
  intro r' _
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;> first | rfl | exact ⟨rfl, rfl⟩

theorem keep_link (d : RSt) (pt vals : List E2) (e : E2) :
    ∀ r', ¬ DepP r' .link → FrR Ti W r' { d with lpt := pt, lfin := e, vals := vals } = FrR Ti W r' d := by
  intro r' _
  refine FrR_congr Ti W r' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro e <;> subst e <;> first | rfl | exact ⟨rfl, rfl⟩

end Fam

#print axioms plain_glue
#print axioms hFrR
#print axioms keep_spL

end Lvm6.K.RideP
