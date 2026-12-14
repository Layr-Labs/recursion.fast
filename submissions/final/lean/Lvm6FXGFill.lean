-- New for P17F (LEAN stream, X): the fill block at the final shape `P17H` and the front's cells on the `schemeGM`
-- history (twin of `Lvm6XFill17`/`Lvm6XFill18`/`Lvm6XFrontIn`, namespace `Lvm6.XG`): `fillIR` copies the opening's
-- round challenges, high parts and final scalars into `FDep`'s cells; `fill_front`, `frontIn`.
import Lvm6FXGFront
import Lvm6FWFollow

/-!
# The fill block and the front's cells at `P17H`

* `tails17` (`P17H`'s tails), `opsG`, **`opsDG_eq`** (`Whir.opsDG = opsG`), `ND = 4983`, `tlD`, `baseD`, `reqs`,
  `fillTab`, **`fillIR`**, `reqOK`, **`fill_ok`** (decided: the copies' ranges and distinct destinations, the requests'
  sources, the counts, 236 copies), `cost_fillIR`, `sizeIR_fillIR` (`≤ 4,960`).
* `ev_at`, `n0_eq`, `req_smp`, `req_rd`, `fin_seg`, **`FrontSeg`**, **`RowsD`**, `frontSeg_of`, **`fillSt`**,
  **`fill_front`**, **`frontIn`** (as at `P17`, on the `schemeGM` history).
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X
open Lvm6.Cert (schemeGM)

/-! ## The fill block -/

/-- **The tails at `P17H`**: `(nh, ht, ko, kq)` per level. -/
def tails17 : ℕ → List Op
  | 0 => tailOps 6 21 32 17 10 0
  | 1 => tailOps 4 20 32 13 5 1
  | _ => tailOps 4 19 32 9 3 2

/-- **The opening's operations of a four-level ladder** (`openOpsOf` with levels 0–2 then the final level 3, its
openings at commitment 3). -/
def openOpsOf4 (rnd : ℕ → ℕ) (tails : ℕ → List Op) (nFin kqF nSum : ℕ) : List Op :=
  (List.replicate (rnd 0) roundOps).flatten ++ (tails 0 ++
  ((List.replicate (rnd 1) roundOps).flatten ++ (tails 1 ++
  ((List.replicate (rnd 2) roundOps).flatten ++ (tails 2 ++
  ((List.replicate (rnd 3) roundOps).flatten ++ (List.replicate nFin .rd ++
    ((.rd :: List.replicate (kqF + 1) .smp) ++ ([.opn 3] ++ sumOps nSum)))))))))

/-- **The opening's operations at `P17H`** (final polynomial 68 scalars, 3 position draws, 6 tail rounds). -/
def opsG : List Op := openOpsOf4 rndD tails17 68 2 6

/-- **W1's opening at `P17H` (`opsDG`) is `opsG`.** -/
theorem opsDG_eq : opsDG = opsG := rfl

/-- The events of tail `i`. -/
def tlD (i : ℕ) : ℕ := (tails17 i).length

/-- Level `i`'s first event in the opening's log. -/
def baseD : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseD i + 7 * rndD i + tlD i

/-- The opening's first event in the history at `P17H`. -/
def ND : ℕ := 4983

/-- `ND` is the history's events before the opening. -/
theorem ND_eq' : ND = (opsOf P17H.levs (sched6 P17H)).length - opsG.length := by decide +kernel

/-- **The requests** at `P17H`: `(event index, cell)`. -/
def reqs : List (ℕ × ℕ) :=
  ((List.range 4).flatMap fun i ↦ (List.range (rndD i)).flatMap fun k ↦
    [(ND + baseD i + 7 * k + 5, FDep.ch i k), (ND + baseD i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 3).flatMap fun i ↦ (List.range (rndD i)).map fun k ↦
    (ND + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k)) ++
  ((List.range 68).map fun k ↦ (ND + baseD 3 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** at `P17H`. -/
def fillTab : List (Bool × ℕ × ℕ) := reqs.flatMap fun r ↦ cpOf (srcsD.getD r.1 default) r.2

/-- **The fill block** at `P17H`. -/
def fillIR : XIR := cpsIR fillTab

/-- A request's source at `P17H`: a draw inside the chain, or a 16-byte read of π, word-aligned. -/
def reqOK (r : ℕ × ℕ) : Bool :=
  match srcsD.getD r.1 default with
  | .smp p => decide (p < nCh6 P17H)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzG)
  | _ => false

/-- The decided facts of the copies. -/
theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 236 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17H.levs (sched6 P17H)).length := by
  decide +kernel

/-- **The fill block's static facts at `P17H`.** -/
theorem fill_ok : fillTab.all (cpOK 33554432 67108864) = true ∧ (fillTab.map fun e ↦ e.2.2).Nodup ∧
    reqs.all reqOK = true ∧ srcsD.length = (opsOf P17H.levs (sched6 P17H)).length ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17H.levs (sched6 P17H)).length ∧ fillTab.length = 236 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_facts
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

/-- `wf_fillIR` (twin at `P17H`). -/
theorem wf_fillIR : WF fillIR := by unfold fillIR; generalize fillTab = tab; exact wf_cpsIR tab
/-- `noLoopT_fillIR` (twin at `P17H`). -/
theorem noLoopT_fillIR : NoLoopT fillIR := by unfold fillIR; generalize fillTab = tab; exact noLoopT_cpsIR tab
/-- `outs_fillIR` (twin at `P17H`). -/
theorem outs_fillIR (t : ℕ) : outs fillIR t = 0 := by unfold fillIR; exact outs_cpsIR t fillTab
/-- `hasOut_fillIR` (twin at `P17H`). -/
theorem hasOut_fillIR : hasOut fillIR = false := by unfold fillIR; exact hasOut_cpsIR fillTab

/-- **The fill block's cost at `P17H`**: at most `4,960` steps. -/
theorem cost_fillIR (t : ℕ) : cost fillIR t ≤ 4960 := by
  have h := cost_cpsIR t fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

/-- **The fill block's size at `P17H`**: at most `4,960` statements. -/
theorem sizeIR_fillIR : sizeIR fillIR ≤ 4960 := by
  have h := sizeIR_cpsIR fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

/-! ## Events and their sources -/

/-- An event of the `P17H` replay satisfies its source. -/
theorem ev_at {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrc S P17H π L) srcsD h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : EvSrc S P17H π L (srcsD.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

/-- **The opening starts at `ND`.** -/
theorem n0_eq {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrc S P17H π L) srcsD h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Whir.whirPG cl).after (h.drop N₀) = some (.ret b)) : N₀ = ND := by
  have h1 := after_length _ (whirPG_follows_opsDG cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := fill_ok
  rw [List.length_drop] at h1
  rw [opsDG_eq] at h1
  rw [ND_eq']
  omega

/-! ## The values the cells receive -/

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

/-- A request's cell after the fill, from a draw: the challenge's `E2` lanes. -/
theorem req_smp (hI : I = (extractorInput c π L).toArray) (hf : List.Forall₂ (EvSrc S P17H π L) srcsD h)
    (hfill : ∀ e ∈ fillTab, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nCh6 P17H, ∀ a, fmAns (fsQ6 P17H π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_at hf he
  have hok := List.all_eq_true.1 fill_ok.2.2.1 _ hr
  unfold reqOK at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsD.getD n default) dst, e ∈ fillTab := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsD.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-- A request's cell after the fill, from a read: the scalar's `E2` lanes. -/
theorem req_rd (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pzG)
    (hf : List.Forall₂ (EvSrc S P17H π L) srcsD h) (hfill : ∀ e ∈ fillTab, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_at hf he
  have hok := List.all_eq_true.1 fill_ok.2.2.1 _ hr
  unfold reqOK at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsD.getD n default) dst, e ∈ fillTab := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsD.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, if_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Values

/-! ## The opening's runs -/

/-- **The final level at offset `N`**: the rounds' challenges and the final scalars are events of `h`. -/
theorem fin_seg {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2} (hR : RunFinE finG (h.drop N) rs sc) :
    rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 68, ∃ x, h[N + 7 * 4 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 28 := (after_length _ (follows_roundsP finG.g 4) h1).trans length_rounds4
  obtain ⟨hlen, hr⟩ := roundsP_run 4 h1
  have hnf : finG.Fv.nf = 68 := by rw [finG_eq]; rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 68 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 4 + k = N + (28 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
    exact b1

/-! ## The cells, as EXG's levels read them -/

/-- The final scalars at `P17H` (`2^6 + 4 = 68`; `SF` at `P17`'s 8). -/
def ChF (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndD i, Lvm6.X.rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    Lvm6.X.rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts (`glueIR_cols`' `hhi`). -/
def HiF (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndD i, Lvm6.X.rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

def SFH (M : Mem) (sc : List E2) : Prop := ∀ k < 68, Lvm6.X.rdE2 M (FDep.s + 2 * k) = sc.getD k 0

/-- **The front's cells on every decomposition of the opening's log** `h.drop ND` into the levels' runs. -/
def FrontSeg (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
    RunMidE midG0 (h.drop ND) rs0 o0 l1 → RunMidE midG1 l1 rs1 o1 l2 → RunMidE midG2 l2 rs2 o2 l3 →
    RunFinE finG l3 rs3 sc →
    ChF M 0 rs0 ∧ ChF M 1 rs1 ∧ ChF M 2 rs2 ∧ ChF M 3 rs3 ∧
      HiF M 0 o0.hi ∧ HiF M 1 o1.hi ∧ HiF M 2 o2.hi ∧ SFH M sc

/-- **The committed rows** at `wB6 i` (`front6_heap`'s). -/
def RowsD (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 4 ∧
    ∀ i < 4, ((commits h).getD i default).1 = ht6 i ∧ ((commits h).getD i default).2.1 = zp6 i + occ6 i ∧
      (∀ p, ∀ t < zp6 i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ ht6 i, ∀ t < occ6 i, rdK M (wB6 i + occ6 i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zp6 i + t) 0

/-- `mem_ch` (twin at `P17H`). -/
theorem mem_ch {i k : ℕ} (hi : i < 4) (hk : k < rndD i) :
    (ND + baseD i + 7 * k + 5, FDep.ch i k) ∈ reqs ∧ (ND + baseD i + 7 * k + 6, FDep.ch i k + 2) ∈ reqs := by
  unfold reqs
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

/-- `mem_hi` (twin at `P17H`). -/
theorem mem_hi {i k : ℕ} (hi : i < 3) (hk : k < rndD i) :
    (ND + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k) ∈ reqs := by
  unfold reqs
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

/-- `mem_s` (twin at `P17H`). -/
theorem mem_s {k : ℕ} (hk : k < 68) : (ND + baseD 3 + 7 * 4 + k, FDep.s + 2 * k) ∈ reqs := by
  unfold reqs
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqs → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqs → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)
include hS

/-- `chF_of` (twin at `P17H`). -/
theorem chF_of {i : ℕ} (hi : i < 4) {rs : List (Rnd E2)} (hl : rs.length = rndD i)
    (hr : ∀ k < rndD i, ∃ c c' : E, h[ND + baseD i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[ND + baseD i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChF M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := mem_ch hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
/-- `hiF_of` (twin at `P17H`). -/
theorem hiF_of {i : ℕ} (hi : i < 3) {hs : List E2}
    (hh : ∀ k < rndD i, ∃ x, h[ND + baseD i + 7 * rndD i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiF M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (mem_hi hi hk) x b1, b2]

include hR in
/-- **A mid level**: from its run at `ND + baseD i`, its cells, and the next level's start. -/
theorem mid_level {n ℓ n' ℓ' : ℕ} (Md : MidLv E2 WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 3) (hℓ : ℓ = rndD i)
    (hnh : Md.L.nh = rndD i) (hT : (tailOps Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = tlD i)
    {rs : List (Rnd E2)} {o : TailOut E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : RunMidE Md (h.drop (ND + baseD i)) rs o l') :
    l' = h.drop (ND + baseD (i + 1)) ∧ ChF M i rs ∧ HiF M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := mid_seg Md hRun
  subst hℓ
  refine ⟨?_, chF_of hS (by omega) e2 e3, hiF_of hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show baseD (i + 1) = baseD i + 7 * rndD i + tlD i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

include hR in
/-- `fin_level` (twin at `P17H`). -/
theorem fin_level {rs : List (Rnd E2)} {sc : List E2} (hRun : RunFinE finG (h.drop (ND + baseD 3)) rs sc) :
    ChF M 3 rs ∧ SFH M sc := by
  obtain ⟨e1, e2, e3⟩ := fin_seg hRun
  refine ⟨chF_of hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (mem_s hk) x b1, b2]

include hR in
/-- **`FrontSeg`** from the requests' cells. -/
theorem frontSeg_of : FrontSeg M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc r0 r1 r2 r3
  have r0' : RunMidE midG0 (h.drop (ND + baseD 0)) rs0 o0 l1 := by simpa only [baseD, Nat.add_zero] using r0
  have n0 : midG0.L.nh = rndD 0 := rfl
  have n1 : midG1.L.nh = rndD 1 := rfl
  have n2 : midG2.L.nh = rndD 2 := rfl
  have t0 : (tailOps midG0.L.nh midG0.ht midG0.wd midG0.L.ko midG0.L.kq midG0.i).length = tlD 0 := rfl
  have t1 : (tailOps midG1.L.nh midG1.ht midG1.wd midG1.L.ko midG1.L.kq midG1.i).length = tlD 1 := rfl
  have t2 : (tailOps midG2.L.nh midG2.ht midG2.wd midG2.L.ko midG2.L.kq midG2.i).length = tlD 2 := rfl
  obtain ⟨q1, c0, h0⟩ := mid_level hS hR midG0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := mid_level hS hR midG1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨q3, c2, h2⟩ := mid_level hS hR midG2 (i := 2) (by norm_num) rfl n2 t2 r2
  rw [show (2 + 1 : ℕ) = 3 from rfl] at q3
  rw [q3] at r3
  obtain ⟨c3, s3⟩ := fin_level hS hR r3
  exact ⟨c0, c1, c2, c3, h0, h1, h2, s3⟩

end Levels

/-! ## The fill on the front -/

/-- The state after the parse, the front and the fill. -/
def fillSt (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR (frontStG (extractorInput c π L))

/-- `notin_dsts` (twin at `P17H`). -/
theorem notin_dsts {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTab.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_ok.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- **`fill_front`**: after `parseIR ; frontIR6 ; fillIR` on the tape of an accepted `S` proof of `pz6` bytes, a log
with no state hit and the tape's size facts: `Inv`, no output, the heap outside `[2^25, 2^26)` as the front left it,
the committed rows, the front's cells on every decomposition of the opening's log, and the opening starts at `ND`. -/
theorem fill_front {Φ : Phases} (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM (prog6 Φ) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzG)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hSt : ¬ StateHit L) :
    Inv (fillSt c π L).M ∧ (fillSt c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillSt c π L).M y = rd (frontStG (extractorInput c π L)).M y) ∧
    RowsD (fillSt c π L).M h ∧ FrontSeg (fillSt c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (Whir.whirPG cl).after (h.drop N₀) = some (.ret b) → N₀ = ND := by
  obtain ⟨-, -, hfor⟩ := front6_hist hF hW hE
  obtain ⟨m1, m2, -, m4⟩ := front6_sem (c := c) hs hq ht hSt
  obtain ⟨-, -, r1, r2, -⟩ := front6_heap hF hW hE hs hq ht hSt
  have hsz : 67108864 ≤ (frontStG (extractorInput c π L)).M.size := by
    rw [frontStG, size_sem, size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    simp only [mem6]; omega
  have hfi : fillIR = cpsIR fillTab := rfl
  have hfs : fillSt c π L = semXIR (extractorInput c π L).toArray (cpsIR fillTab)
      (frontStG (extractorInput c π L)) := by rw [fillSt, hfi]
  obtain ⟨f1, f2, f3, f4, -⟩ := cpsIR_sem (extractorInput c π L).toArray 33554432 67108864 fillTab _ m1 hsz
    fill_ok.1 fill_ok.2.1
  rw [hfs]
  have hfr : ∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (cpsIR fillTab) (frontStG (extractorInput c π L))).M y =
        rd (frontStG (extractorInput c π L)).M y := fun y hy hy' => f2 y hy (notin_dsts hy')
  refine ⟨f3, f4.trans m2, hfr, ⟨r1, fun i hi => ?_⟩, ?_, fun cl N₀ b hN => n0_eq hfor hN⟩
  · obtain ⟨a1, a2, a3, a4⟩ := r2 i hi
    refine ⟨a1, a2, a3, fun p hp t htt => ?_⟩
    rw [← a4 p hp t htt]
    unfold rdK
    have hw : 134217728 ≤ wB6 i := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp only [wB6] <;> omega
    rw [hfr _ (by simp only [regs]; omega) (Or.inr (by omega))]
  · exact frontSeg_of (fun n dst hr cc he => req_smp rfl hfor f1 m4 hr he)
      (fun n dst hr x he => req_rd rfl rfl hs hfor f1 hr he)

/-- **`frontIn`**: `fill_front` under `¬ Bad L` (no state hit) for phases with the deployed opening. -/
theorem frontIn {Φ : Phases} (hF : PhasesFollow Φ P17H) (hw : Φ.whir = whirAtU)
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM (prog6 Φ) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzG)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Lvm.FS.Bad L) :
    Inv (fillSt c π L).M ∧ (fillSt c π L).o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) →
      rd (fillSt c π L).M y = rd (frontStG (extractorInput c π L)).M y) ∧
    RowsD (fillSt c π L).M h ∧ FrontSeg (fillSt c π L).M h ∧
    ∀ (cl : StackClaim6) (N₀ : ℕ) (b : Bool), (Whir.whirPG cl).after (h.drop N₀) = some (.ret b) → N₀ = ND :=
  fill_front hF (fun cl ↦ by rw [hw]; exact qlen_whirAtU_P17H cl) hE hs hq ht (notStateHit_of_notBad6 hB)

end Lvm6.XG
