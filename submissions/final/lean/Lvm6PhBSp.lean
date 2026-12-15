-- Shape B sponge phase (`M = 22`, `κ_s = 13`, `D = 3, S = 8` unpacked multi-segment GKR with `b1-mid`,
-- two-half link `hh = 12, xl = 10` with `b1-link`, clean power-of-2 `placeB` offsets).
import Lvm6SpPhase
import Lvm6KsHHalf
import Lvm6Q2Place
import Lvm6KMultiSpongeB

/-!
# The shape-B sponge phase (`M = 22`, `κ_s = 13`, `D = 3, S = 8`)

Placements (`Lvm6Q2Place.placeB`):
* `SP`: half-slots `0..24` (`200·2^13` words from `0`, selector `0` on 1 bit)
* `Y`: sub-slots `200..224` of `2^13` words (`x + 2^13·(200 + l)`)
* `X`: blocks `928..944` of `2^11` words (`i + 2^11·(928 + l)`, `i = i' + 1024·t`, `29·2^16 = 928·2^11`)
* `STREAM`: child `t`'s half-slot `streamSlotB t = 30 + t` (`17x + l + 2^16·(30 + t)`, `x < 3072`)

* `SGoodB q`: `KBB.RegionValidB 13` and `OutRel 13 25` on `SP`/`Y`, `SpongeLink 13 contRowsB` with `msgH 12 10`.
* `spSB o kc`: slices at `(pt, bits 0 on 1)` and claims `cOutB`, `cTiedB`, `cLinkB` at 22 variables.
* **`claims_of_holdsB`**, **`bodySpecB`**, **`spongeBodyB_follows`**, **`spongeBodyB_noCommit`**.
-/

set_option autoImplicit false

namespace Lvm6.SPB

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V Lvm6.K Lvm6.SP Lvm6.KsH
open Lvm.ASM (εS)
open Finset

/-! ## Placements and the relation -/

/-- Stream half-slot of child `t` (`30` for copy A, `31` for copy B, each `2^16` words). -/
def streamSlotB (t : ℕ) : ℕ := if t = 0 then 30 else 31

/-- `SP` (`200·2^13` words from `0`, inside `[0, 2^21)`). -/
def spOfB (q : Stack) (x : ℕ) : K := q x

/-- `Y`'s lane `l` at row `x` (sub-slot `200 + l` of `2^13` words). -/
def yOfB (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 13 * (200 + l))

/-- Child `t`'s stream word `17x + l` (half-slot `streamSlotB t` of `2^16` words). -/
def mOfB (q : Stack) (t x l : ℕ) : K := q (17 * x + l + 2 ^ 16 * streamSlotB t)

/-- `X(i, l)` (blocks `928 + l` of `2^11` words, from `29·2^16 = 928·2^11`). -/
def xOfB (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 11 * (928 + l))

/-- The continuation rows of both halves (`rowsH 12 contRows6`). -/
def contRowsB : List ℕ := rowsH 12 contRows6

theorem contRowsB_bounds : ∀ i ∈ contRowsB, 1 ≤ i ∧ i < 2 ^ 13 := by
  intro i hi
  simp only [contRowsB, rowsH, List.mem_append, List.mem_map] at hi
  rcases hi with h | ⟨r, hr, rfl⟩
  · have := contRows6_bounds i h; omega
  · have := contRows6_bounds r hr; omega

theorem contRowsB_nodup : contRowsB.Nodup := by
  unfold contRowsB rowsH
  refine List.nodup_append.2 ⟨contRows6_nodup, contRows6_nodup.map fun a b h ↦ by simpa using h, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have h1 := contRows6_bounds a ha
  have h2 := contRows6_bounds r hr
  omega

/-- The two-half sponge link on the stack (`h = 13`, halves of `2^12` rows, split `3072`). -/
def LinkRelB (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 13 contRowsB (spOfB q) (fun i l ↦ yOfB q l i) (msgH 12 10 (mOfB q) (xOfB q))

/-- **The sponge relation of a shape-B stack.** -/
def SGoodB (q : Stack) : Prop :=
  KBB.RegionValidB 13 (spOfB q) ∧ Lvm.KG.OutRel 13 25 (spOfB q) (yOfB q) ∧ LinkRelB q

/-! ## The program and its output -/

/-- Claim 2 (unified `c_tot`): committed middle states + output `Y` (`25(m+1)+l`, `m < 8, l < 25`),
selector 0 on the 9 bits above `r` (`13 + 9 = 22`), weighted by `(r_seg, r_x, r_y)`. -/
def cOutB (o : K.SpOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 8 ×ˢ range 25,
      eqAtF (o.2.2.1.sl.take 3) i.1 *
        (eqAtF ((o.2.2.1.sl.drop 3).take 3) (i.2 % 5) * eqAtF (o.2.2.1.sl.drop 6) (i.2 / 5)) *
      eqPt (o.1 ++ bitsF (25 * (i.1 + 1) + i.2) 9) pt,
    o.2.2.1.cout)

/-- `b1-link`: the link's coordinates `ρ ‖ λ` (`13 + 5 = 18` coords) as a `LinkOut`. -/
def lkOfB (kc : List E2) : LinkOut := (kc, (kc.take 13, 0), [])

/-- Link `in` at `ρ` (`SP` lane `l`: sub-slot `l` of `2^13` words on 9 bits, `13 + 9 = 22`). -/
def cInB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 25, eqAtF (lk.1.drop 13) l * eqPt (lk.2.1.1 ++ bitsF l 9) pt, lk.2.2.getD 1 0)

/-- Link `M`: `Σ_l ω_l Σ_t eq(ρ_12, t) Σ_{x<3072} eq(ρ_{<12}, x)·M_t(x, l)` at the stream words on 22 bits. -/
def cMB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 3072), eqAtF (lk.1.drop 13) i.1 *
      (eqAtF [lk.2.1.1.getD 12 0] i.2.1 * eqAtF (lk.2.1.1.take 12) i.2.2) *
      eqPt (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) pt,
    lk.2.2.getD 2 0)

/-- Link `X`: `Σ_l ω_l X̃_l(ρ_{<10} ‖ ρ_12)` (block `928 + l` of `2^11` words on 11 bits, `11 + 11 = 22`). -/
def cXB (lk : LinkOut) : StackClaim6 :=
  (fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 13) l *
      eqPt (lk.2.1.1.take 10 ++ [lk.2.1.1.getD 12 0] ++ bitsF (928 + l) 11) pt,
    lk.2.2.getD 3 0)

/-- Link `Y` shifted: `Σ_{k, l} Sc(ρ, k)·ω_l·Y_l(k)` (sub-slot `200 + l` of `2^13` words on 9 bits, `13 + 9 = 22`). -/
def wYB (kc : List E2) (pt : List E2) : E2 :=
  ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2 *
    eqPt (bitsF i.1 13 ++ bitsF (200 + i.2) 9) pt

/-- **Claim 4 (`b1-link`)**: the link's zero test at `(ρ, λ)` as one stack claim of value 0 (`KsH.LinkSumB`). -/
def cLinkB (kc : List E2) : StackClaim6 :=
  (fun pt ↦ wYB kc pt + (cInB (lkOfB kc)).1 pt + (cMB (lkOfB kc)).1 pt +
      selXHF 12 10 (kc.take 13) * (cXB (lkOfB kc)).1 pt, 0)

/-- **The shape-B sponge output**: the slices at `(pt, bits 0 on 1)` (`21 + 1 = 22` coords) and claims `cOutB`, `cLinkB`. -/
def spSB (o : K.SpOut) (kc : List E2) : TreeOut :=
  ⟨⟨o.2.2.2.pt ++ bitsF 0 1, fun z ↦ o.2.2.2.s.getD z 0⟩,
    cOutB o :: [cLinkB kc]⟩

/-- **The shape-B sponge body**: multi-segment caller and core at `h = 13`, two-half link (`hh = 12`). -/
def spongeBodyB : VerifierProgram TreeOut :=
  KBB.spCaller6Multi 13 >>= fun o ↦ ksLinkProgB 12 >>= fun kc ↦ pure (spSB o kc)

/-! ## The claims -/

/-- A sum of point weights' value (`sum_holds` as an equation). -/
theorem sum_val {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x) =
      ∑ i ∈ s, a i * stepMleK m (p i) q :=
  (sum_holds s a p hp (q := q)
    (v := ∑ x : Fin (2 ^ m), (∑ i ∈ s, a i * eqPt (p i) (boolPt m x)) * algebraMap K E2 (q x))
    (by unfold StackClaim6.Holds; rfl)).symm

/-- **The shape-B sponge claims give the multi-segment core's and the two-half link's** at 22 stack variables. -/
theorem claims_of_holdsB {o : K.SpOut} (hs : KBB.SpongeShapeB 13 o) {kc : List E2}
    (hc : kc.length = 12 + 1 + 5) {q : Stack} (hH : (spSB o kc).Holds 22 q) :
    KsH.LinkSumB 12 10 contRowsB (spOfB q) (fun x l ↦ yOfB q l x) (mOfB q) (xOfB q) kc ∧
      KBB.SpongeClaimsB 13 25 (spOfB q) (yOfB q) o := by
  obtain ⟨hr, -, -, -, -, hpt, hsl⟩ := hs
  have hρ : (kc.take 13).length = 13 := by simp [hc]
  have hC : ∀ c ∈ (spSB o kc).claims, c.Holds 22 q := hH.2
  refine ⟨?_, ?_, ⟨?_, ?_, fun i hi ↦ ?_⟩⟩
  · have hL := hC (cLinkB kc) (List.mem_cons_of_mem _ List.mem_cons_self)
    unfold StackClaim6.Holds at hL
    simp only [cLinkB, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hL
    have eA := sum_val (m := 22) (range (2 ^ 13) ×ˢ range 25)
      (fun i ↦ scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2)
      (fun i ↦ bitsF i.1 13 ++ bitsF (200 + i.2) 9) (fun i _ ↦ by simp) q
    have eB := sum_val (m := 22) (range 25) (fun l ↦ eqAtF (kc.drop 13) l)
      (fun l ↦ kc.take 13 ++ bitsF l 9) (fun l _ ↦ by simp [hρ]) q
    have eC := sum_val (m := 22) (range 17 ×ˢ (range 2 ×ˢ range 3072))
      (fun i ↦ eqAtF (kc.drop 13) i.1 * (eqAtF [(kc.take 13).getD 12 0] i.2.1 * eqAtF ((kc.take 13).take 12) i.2.2))
      (fun i ↦ bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) (fun i _ ↦ by simp) q
    have eD := sum_val (m := 22) (range 17) (fun l ↦ eqAtF (kc.drop 13) l)
      (fun l ↦ (kc.take 13).take 10 ++ [(kc.take 13).getD 12 0] ++ bitsF (928 + l) 11)
      (fun l _ ↦ by simp [hρ]) q
    have vA : ∑ i ∈ range (2 ^ 13) ×ˢ range 25, scKF contRowsB (kc.take 13) i.1 * eqAtF (kc.drop 13) i.2 *
        stepMleK 22 (bitsF i.1 13 ++ bitsF (200 + i.2) 9) q =
        ∑ l ∈ range 25, eqAtF (kc.drop 13) l *
          ∑ k ∈ range (2 ^ (12 + 1)), scKF contRowsB (kc.take (12 + 1)) k * kF (yOfB q l k) := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk
      rw [blockN (m := 22) (bitsF_length _ _) rfl (by norm_num; omega), stepMleK_bits hk']
      unfold yOfB
      ring
    have vB : ∑ l ∈ range 25, eqAtF (kc.drop 13) l * stepMleK 22 (kc.take 13 ++ bitsF l 9) q =
        ∑ l ∈ range 25, eqAtF (kc.drop (12 + 1)) l *
          stepMleF (12 + 1) (kc.take (12 + 1)) (fun x ↦ spOfB q (x + 2 ^ (12 + 1) * l)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 22) hρ rfl (by norm_num; omega), stepMleF_eq]
      rfl
    have vC : ∑ i ∈ range 17 ×ˢ (range 2 ×ˢ range 3072), eqAtF (kc.drop 13) i.1 *
        (eqAtF [(kc.take 13).getD 12 0] i.2.1 * eqAtF ((kc.take 13).take 12) i.2.2) *
        stepMleK 22 (bitsF (17 * i.2.2 + i.1 + 2 ^ 16 * streamSlotB i.2.1) 22) q =
        ∑ l ∈ range 17, eqAtF (kc.drop (12 + 1)) l * ∑ t ∈ range 2, eqAtF [(kc.take (12 + 1)).getD 12 0] t *
          ∑ x ∈ range (Lvm.KG.ksSplitN 12 10), eqAtF ((kc.take (12 + 1)).take 12) x * kF (mOfB q t x l) := by
      rw [Finset.sum_product, ksSplit_eq]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.1 ht
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := Finset.mem_range.1 hx
      rw [stepMleK_bits (by simp only [streamSlotB]; split <;> omega)]
      unfold mOfB
      ring
    have vD : ∑ l ∈ range 17, eqAtF (kc.drop 13) l *
        stepMleK 22 ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0] ++ bitsF (928 + l) 11) q =
        ∑ l ∈ range 17, eqAtF (kc.drop (12 + 1)) l *
          stepMleF (10 + 1) ((kc.take (12 + 1)).take 10 ++ [(kc.take (12 + 1)).getD 12 0]) (fun j ↦ xOfB q j l) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 22) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
      rfl
    unfold KsH.LinkSumB
    simp only [wYB, cInB, cMB, cXB, lkOfB] at hL
    linear_combination hL - eA - eB - eC - selXHF 12 10 (kc.take 13) * eD - vA - vB - vC -
      selXHF 12 10 (kc.take 13) * vD
  · have h := sum_holds (range 8 ×ˢ range 25)
      (fun i ↦ eqAtF (o.2.2.1.sl.take 3) i.1 *
        (eqAtF ((o.2.2.1.sl.drop 3).take 3) (i.2 % 5) * eqAtF (o.2.2.1.sl.drop 6) (i.2 / 5)))
      (fun i ↦ o.1 ++ bitsF (25 * (i.1 + 1) + i.2) 9) (fun i _ ↦ by simp [hr])
      (hC _ List.mem_cons_self)
    rw [← h, KBB.MidSumB, Finset.sum_product, Finset.sum_range_succ (n := 7)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ ?_) ?_
    · have hm' := Finset.mem_range.1 hm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 22) hr rfl (by norm_num; omega)]
      unfold spOfB
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' := Finset.mem_range.1 hl
      rw [blockN (m := 22) hr rfl (by norm_num; omega)]
      unfold yOfB
      have hfn : (fun x ↦ q (x + 2 ^ 13 * (25 * (7 + 1) + l))) =
          (fun x ↦ q (1638400 + l * 8192 + x)) := funext fun x ↦ congrArg q (by omega)
      rw [hfn]
      ring
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [spSB] at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 0 1) (boolPt 22 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 0 1 : List E2).length = 22 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 0 < 2 ^ 1) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; simp [spOfB]

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The shape-B sponge body**: multi-segment caller and core at `h = 13` with the link relation carried,
the two-half link (`hh = 12, xl = 10`) with the caller's claims carried, then the placement. -/
noncomputable def bodySpecB (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec spongeBodyB (Doomed C (fun q ↦ SGoodB (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist) εS 0 0 :=
  ((KBB.spongeSpecMulti 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOfB (stk q))
      (fun q ↦ yOfB (stk q)) (fun q ↦ LinkRelB (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : KBB.SpongeShapeB 13 o then
    ((ksLinkSpecB hst hcard 12 10 (by norm_num) contRowsB contRowsB_bounds
        (fun q ↦ spOfB (stk q)) (fun q x l ↦ yOfB (stk q) l x) (fun q ↦ mOfB (stk q))
        (fun q ↦ xOfB (stk q)) (fun q ↦ KBB.SpongeClaimsB 13 25 (spOfB (stk q)) (yOfB (stk q)) o ∧ R q)).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kc ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q) ∧ R q) hist)
        (spSB o kc)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claims_of_holdsB hs hd.1 hH).1, (claims_of_holdsB hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The schedule and no commitment -/

/-- `b1-link`: shape B's link items, the coordinates only (`ρ ‖ λ`, `G(1)` each). -/
def linkItemsB (hk : ℕ) : List Item := rep (hk + 5) [.G 1]

theorem ksLinkB_follows (L : List V.Lev) (hh : ℕ) :
    Follows (ksLinkProgB hh) (opsOf L (linkItemsB (hh + 1))) :=
  (QK.fq_e2Samples L _ 1 _).follows

/-- Shape B's sponge items: multi-segment caller and core at `h = 13`, the link at `h = 13`. -/
theorem spongePart_P17B : spongePartB P17B = KBB.spItemsB 13 ++ linkItemsB 13 := by
  decide +kernel

/-- **The shape-B sponge body follows `spongePartB P17B`**. -/
theorem spongeBodyB_follows (L : List V.Lev) : Follows spongeBodyB (opsOf L (spongePartB P17B)) := by
  rw [spongePart_P17B, opsOf_append, ← List.append_nil (opsOf L (linkItemsB 13))]
  exact Follows.bind' (KBB.spCaller6Multi_follows L 13 (by norm_num)) fun _ ↦
    Follows.bind' (ksLinkB_follows L 12) fun _ ↦ rfl

/-- **The shape-B sponge body commits nothing.** -/
theorem spongeBodyB_noCommit : Stmt.noCommit spongeBodyB := by
  refine QK.nc_of_follows (spongeBodyB_follows []) ?_
  rw [spongePart_P17B]
  refine QK.ops_nocap [] _ (QK.allS_append ?_ ?_)
  · rw [KBB.spItemsB_eq]
    exact QK.allS_append (QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _)
      (QK.allS_append (by simp [QK.AllS, QK.simpleB])
        (QK.allS_append (KBB.allS_headB 13)
          (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS, QK.simpleB]))))
  · rw [linkItemsB]
    exact QK.allS_rep (by simp [QK.AllS, QK.simpleB]) _

end Lvm6.SPB
