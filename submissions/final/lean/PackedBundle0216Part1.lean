import Lvm6XDescProg
import PackedBundle0176
import PackedBundle0172Part1

section ScopeLvm6XDescLoad
-- lvm6 X6b (X4 §6 item 1): loaders that read the rows. X4's `LoadOk` fixes the lane's values for every state, which
-- a loader reading the heap cannot meet; `LoadOkB` takes them as a function of the heap below the scratch `B` (the
-- rows `read6IR` left), and the round's semantics is re-proved with it (`lanesIR_semB`, `roundIR_semB`,
-- `roundX_semB`). The loader of the round on the committed word (`ldRow`: one strided copy) meets it (`ldRow_ok`),
-- and its words are W1's `E2` lane components (`coord_laneVal`). New.




/-!
# Loaders from the rows

* **`LoadOkB I ld ℓ B M₀ y`**: from any state whose heap below `B` is `M₀`'s (and `fdEnd B ℓ` words), the loader
  writes `y` at `yA B ℓ` and no other heap word, keeps `Inv` and the output. `LoadOk → LoadOkB`.
* **`lanesIR_semB`**, **`roundIR_semB`**: X4's `lanesIR_sem`/`roundIR_sem` with `LoadOkB` (the round keeps the heap
  below `B`, so every lane's loader sees `M₀`). **`roundX_semB`**: after the agreement-set builder (`SbOk`).
* **`ldRow wB occ w B ℓ`** `= mcpIR (2^ℓ) (wB + w) occ (yA B ℓ)`: word `w` of every row (`read6IR`'s layout
  `wB + occ·p + w`). **`ldRow_ok`**: `LoadOkB … (fun p ↦ rdK M₀ (wB + occ·p + w))` when the rows lie below `B`.
* **`coord_laneVal`**: the `K`-components (`basisE2`) of W1's `E2` lane `s` of a row at levels `≥ 1` are the row's
  words `2s` and `2s + 1`: the round on the committed word loads lane `s`'s component `i` with `ldRow … (2s + i)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- **A loader reading the heap below `B`.** -/
def LoadOkB (I : Array Word) (ld : XIR) (ℓ B : ℕ) (M₀ : Mem) (y : ℕ → BF64) : Prop :=
  ∀ s : St, Inv s.M → fdEnd B ℓ ≤ s.M.size → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
    (∀ j < 2 ^ ℓ, rdK (semXIR I ld s).M (yA B ℓ + j) = y j) ∧ Inv (semXIR I ld s).M ∧ (semXIR I ld s).o = s.o ∧
    ∀ x, regs ≤ x → (x < yA B ℓ ∨ yA B ℓ + 2 ^ ℓ ≤ x) → rd (semXIR I ld s).M x = rd s.M x

theorem LoadOk.loadOkB {I : Array Word} {ld : XIR} {ℓ B : ℕ} {y : ℕ → BF64} (h : LoadOk I ld ℓ B y) (M₀ : Mem) :
    LoadOkB I ld ℓ B M₀ y :=
  fun s hM _ _ ↦ h s hM

/-- **The lanes on the machine**, with loaders reading the heap below `B`. -/
theorem lanesIR_semB (I : Array Word) {N ℓ B colB str : ℕ} {S : List ℕ} (ld : ℕ → XIR) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) :
    ∀ (n l : ℕ) (s : St), Inv s.M → LamOk N ℓ B S s.M → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      colB + str * (l + n) < 2 ^ 64 →
      colB + str * (l + n) ≤ s.M.size → (∀ i < n, LoadOkB I (ld (l + i)) ℓ B M₀ (ys (l + i))) →
      (∀ i < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M
          (colB + str * (l + i) + x) = fd1 N ℓ S (ys (l + i)) x) ∧
      Inv (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M ∧
      (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).o = s.o ∧
      LamOk N ℓ B S (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M ∧
      ∀ r, regs ≤ r → (r < B ∨ (fdEnd B ℓ ≤ r ∧ r < colB + str * l) ∨ colB + str * (l + n) ≤ r) →
        rd (semXIR I (lanesIR N ℓ S.length B colB str ld n l) s).M r = rd s.M r
  | 0, _, _, hM, hL, _, _, _, _ => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hM, rfl, hL, fun _ _ _ ↦ rfl⟩
  | n + 1, l, s, hM, hL, h0, h64, hsz, hld => by
    have hB' : 256 ≤ B := hB
    have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
    have eG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
    have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
    have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
    have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
    have e1 : str * (l + 1) = str * l + str := by ring
    have e2 : str * (l + (n + 1)) = str * l + str + str * n := by ring
    have e3 : str * (l + 1 + n) = str * l + str + str * n := by ring
    rw [e2] at h64 hsz
    simp only [lanesIR, semXIR_seq]
    -- the loader
    obtain ⟨a1, a2, a3, a4⟩ := (by simpa using hld 0 (by omega) : LoadOkB I (ld l) ℓ B M₀ (ys l)) s hM
      (by omega) h0
    have z1 := size_sem I (ld l) s
    have L1 : LamOk N ℓ B S (semXIR I (ld l) s).M := lamOk_of_frame' hN64 hL
      (fun x hx _ hx' ↦ a4 x hx (by omega)) hB hm
    have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I (ld l) s).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [a4 x hx (by omega), h0 x hx hxB]
    generalize semXIR I (ld l) s = s1 at a1 a2 a3 a4 z1 L1 h01
    -- the lane
    obtain ⟨b1, b2, b3, b4⟩ := laneIR_sem I s1 a2 (y := ys l) hN hN64 hB (by omega) (by omega) hm hSn L1 a1
    have z2 := size_sem I (laneIR N ℓ S.length B) s1
    have h02 : ∀ x, regs ≤ x → x < B → rd (semXIR I (laneIR N ℓ S.length B) s1).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [b4 x hx (by omega), h01 x hx hxB]
    generalize semXIR I (laneIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 z2 h02
    -- the copy
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s2 b2 (n := 2 ^ ℓ) (src := outA B ℓ) (str := 1)
      (dst := colB + str * l) (by omega) (by omega) (by norm_num) (by simp only [regs]; omega)
      (by omega) (by omega) (fun i hi ↦ Or.inl (by omega)) (fun i _ ↦ by simp only [regs]; omega)
    have c4 := sem_o I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2 (hasOut_mcpIR _ _ _ _)
    have z3 := size_sem I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2
    have h03 : ∀ x, regs ≤ x → x < B →
        rd (semXIR I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2).M x = rd M₀ x := fun x hx hxB ↦ by
      rw [c2 x hx (Or.inl (by omega)), h02 x hx hxB]
    generalize semXIR I (mcpIR (2 ^ ℓ) (outA B ℓ) 1 (colB + str * l)) s2 = s3 at c1 c2 c3 c4 z3 h03
    have L3 : LamOk N ℓ B S s3.M := lamOk_of_frame' hN64 L1 (fun x hx hxE hx' ↦ by
      rw [c2 x hx (Or.inl (by omega)), b4 x hx (by omega)]) hB hm
    -- the remaining lanes
    obtain ⟨d1, d2, d3, d4, d5⟩ := lanesIR_semB I ld M₀ ys hN hN64 hB hm hSn hcol hstr n (l + 1) s3 c3 L3 h03
      (by rw [e3]; omega) (by rw [e3]; omega)
      (fun i hi ↦ by have := hld (i + 1) (by omega); rwa [show l + (i + 1) = l + 1 + i by omega] at this)
    refine ⟨fun i hi x hx ↦ ?_, d2, d3.trans (c4.trans (b3.trans a3)), d4, fun r hr hr' ↦ ?_⟩
    · rcases i with _ | i
      · simp only [Nat.add_zero]
        rw [← b1 x hx]
        refine rdK_eq ((d5 _ (by simp only [regs]; omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans ?_)
        rw [c1 x hx, Nat.one_mul]
      · have := d1 i (by omega) x hx
        rwa [show l + 1 + i = l + (i + 1) by omega] at this
    · rw [d5 r hr (by omega), c2 r hr (by omega), b4 r hr (by omega), a4 r hr (by omega)]

/-- **One descent round on the machine**, with loaders reading the heap below `B`. -/
theorem roundIR_semB (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str n : ℕ} {S : List ℕ}
    (ld : ℕ → XIR) (M₀ : Mem) (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0)) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * n < 2 ^ 64) (hsz : colB + str * n ≤ s.M.size)
    (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) (hld : ∀ q < n, LoadOkB I (ld q) ℓ B M₀ (ys q)) :
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M ∧
      (semXIR I (roundIR N ℓ S.length B colB str ld n) s).o = s.o ∧
      ∀ r, regs ≤ r → (r < B ∨ (fdEnd B ℓ ≤ r ∧ r < colB) ∨ colB + str * n ≤ r) →
        rd (semXIR I (roundIR N ℓ S.length B colB str ld n) s).M r = rd s.M r := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  rw [roundIR, semXIR_seq]
  obtain ⟨a1, a2, a3, a4⟩ := lamIR_sem I s hM hN hN64 hB (by omega) (by omega) hm hSn hS
  have z1 := size_sem I (lamIR N ℓ S.length B) s
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I (lamIR N ℓ S.length B) s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl hxB), h0 x hx hxB]
  generalize semXIR I (lamIR N ℓ S.length B) s = s1 at a1 a2 a3 a4 z1 h01
  obtain ⟨d1, d2, d3, -, d5⟩ := lanesIR_semB I ld M₀ ys hN hN64 hB hm hSn hcol hstr n 0 s1 a2 a1 h01
    (by simpa using h64) (by simpa [z1] using hsz) (fun i hi ↦ by simpa using hld i hi)
  refine ⟨fun q hq x hx ↦ by simpa using d1 q hq x hx, d2, d3.trans a3, fun r hr hr' ↦ ?_⟩
  rw [d5 r hr (by rw [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; exact hr'), a4 r hr (by omega)]

/-- **A round of `descX6` on the machine**: the builder (`SbOk`), then `roundIR_semB`. -/
theorem roundX_semB (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str : ℕ} {r : RoundX} {S : List ℕ}
    {Pre : St → Prop} (hP : Pre s) (hsb : SbOk I r.sb B S Pre) (hmS : S.length = r.m) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * r.n < 2 ^ 64)
    (hsz : colB + str * r.n ≤ s.M.size) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hld : ∀ q < r.n, LoadOkB I (r.ld q) ℓ B M₀ (ys q)) :
    (∀ q < r.n, ∀ x < 2 ^ ℓ, rdK (semXIR I (roundX N ℓ B colB str r) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (roundX N ℓ B colB str r) s).M ∧ (semXIR I (roundX N ℓ B colB str r) s).o = s.o ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * r.n ≤ x) →
        rd (semXIR I (roundX N ℓ B colB str r) s).M x = rd s.M x := by
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM
  have z1 := size_sem I r.sb s
  have eS : sA B = B + 4096 := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I r.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  rw [roundX, semXIR_seq, ← hmS]
  generalize semXIR I r.sb s = s1 at a1 a2 a3 a4 z1 h01
  obtain ⟨b1, b2, b3, b4⟩ := roundIR_semB I s1 a2 r.ld M₀ ys hN hN64 hB hm hSn a1 hcol hstr h64
    (by rw [z1]; exact hsz) h01 hld
  refine ⟨b1, b2, b3.trans a3, fun x hx hx' ↦ ?_⟩
  rw [b4 x hx (by omega), a4 x hx (by omega)]

/-! ## The loader of the committed word -/

/-- **Word `w` of every row** to the lane's values (`read6IR`'s layout: row `p` at `wB + occ·p`). -/
def ldRow (wB occ w B ℓ : ℕ) : XIR := mcpIR (2 ^ ℓ) (wB + w) occ (yA B ℓ)

/-- **`ldRow` is a part within `ldCap`** at every deployed level (`16 + 13·2^ℓ ≤ 2^26` for `ℓ ≤ 21`). -/
theorem ldRow_part (wB occ w B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 21) : PartOk (ldRow wB occ w B ℓ) ldCap where
  wf := wf_mcpIR ..
  noLoopT := noLoopT_mcpIR ..
  outs t := outs_mcpIR _ _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [ldRow, cost_mcpIR _ _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- **The loader of the committed word meets `LoadOkB`**: lane value `p` is word `w` of row `p` in `M₀`. -/
theorem ldRow_ok (I : Array Word) {wB occ w B ℓ : ℕ} (M₀ : Mem) (hwB : regs ≤ wB) (hw : w < occ)
    (hocc : occ ≤ 4096) (hrows : wB + occ * 2 ^ ℓ ≤ B) (h64 : fdEnd B ℓ < 2 ^ 64) :
    LoadOkB I (ldRow wB occ w B ℓ) ℓ B M₀ (fun p ↦ rdK M₀ (wB + occ * p + w)) := by
  intro s hM hsz h0
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hsrc : ∀ i < 2 ^ ℓ, wB + w + occ * i < B := fun i hi ↦ by
    have : occ * (i + 1) ≤ occ * 2 ^ ℓ := Nat.mul_le_mul_left occ hi
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s hM (n := 2 ^ ℓ) (src := wB + w) (str := occ) (dst := yA B ℓ)
    (by omega) (by omega) (by omega) (by simp only [regs] at hwB ⊢; omega) (by omega) (by omega)
    (fun i hi ↦ Or.inl (by have := hsrc i hi; omega)) (fun i _ ↦ by simp only [regs] at hwB ⊢; omega)
  refine ⟨fun j hj ↦ ?_, c3, sem_o I _ s (hasOut_mcpIR _ _ _ _), fun x hx hx' ↦ c2 x hx hx'⟩
  show rdK (semXIR I (mcpIR (2 ^ ℓ) (wB + w) occ (yA B ℓ)) s).M (yA B ℓ + j) = rdK M₀ (wB + occ * j + w)
  unfold rdK
  rw [c1 j hj, h0 _ (by simp only [regs] at hwB ⊢; omega) (hsrc j hj),
    show wB + w + occ * j = wB + occ * j + w by ring]

/-- **W1's `E2` lane `s` of a row (levels `≥ 1`) has `K`-components the row's words `2s`, `2s + 1`.** -/
theorem coord_laneVal (row : List BF64) (s : ℕ) :
    basisE2.coord 0 (Lvm6.Whir.laneVal false row s) = row.getD (2 * s) 0 ∧
      basisE2.coord 1 (Lvm6.Whir.laneVal false row s) = row.getD (2 * s + 1) 0 := by
  simp [basisE2, Lvm6.Whir.laneVal, Module.Basis.coord_apply]

end Lvm6.X

end ScopeLvm6XDescLoad

section ScopeLvm6XGlueCp
-- lvm6 EXG (DP6 §2 item 2): the scatter copy `scpIR n src str dst` (`M[dst + str·i] := M[src + i]`, `i < n`), the
-- mirror of season 1's `mcpIR` (LvmXCopy: `M[dst + i] := M[src + str·i]`) with the stride on the destination; the
-- level glue interleaves a decoded tuple's lanes with it. Proofs follow `mcpBody_sem`/`mcpLoop_sem`/`mcpIR_sem`. New.


/-!
# The scatter copy

* `scpBody`: `M[yDs] := M[ySr]`, `ySr += 1`, `yDs += yStr`; `scpLoop n`, `scpIR n src str dst` (the pointers set).
* **`scpIR_sem`**: `n` words `M[dst + str·i] := M[src + i]`; every other heap cell kept; `Inv`.
* `cost_scpIR` (`16 + 13 n`), `sizeIR_scpIR` (`30`), `wf_scpIR`, `noLoopT_scpIR`, `outs_scpIR`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X

attribute [local irreducible] entryK storeM

/-- One word: `M[yDs] := M[ySr]`, `ySr += 1`, `yDs += yStr`. -/
def scpBody : XIR :=
  .seq (.load yV ySr) (.seq (.store yDs yV) (.blk [.op .add ySr ySr cOne, .op .add yDs yDs yStr]))

/-- `n` words from the pointers in `ySr`, `yDs`, `yStr`. -/
def scpLoop (n : ℕ) : XIR := .seq (.blk [.const yN (toWord n)]) (.loopK yC yN (toWord n) scpBody)

/-- **The scatter copy** `M[dst + str·i] := M[src + i]`, `i < n`. -/
def scpIR (n src str dst : ℕ) : XIR :=
  .seq (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) (scpLoop n)

theorem wf_scpIR (n src str dst : ℕ) : WF (scpIR n src str dst) := by
  simp +decide [scpIR, scpLoop, scpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, cTmp]

theorem noLoopT_scpIR (n src str dst : ℕ) : NoLoopT (scpIR n src str dst) := by
  simp [scpIR, scpLoop, scpBody, NoLoopT]

theorem outs_scpIR (n src str dst t : ℕ) : outs (scpIR n src str dst) t = 0 := by
  simp [scpIR, scpLoop, scpBody, outs]

theorem cost_scpIR (n src str dst t : ℕ) (hn : n < 2 ^ 64) : cost (scpIR n src str dst) t = 16 + 13 * n := by
  simp only [scpIR, scpLoop, scpBody, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hn]
  norm_num; ring

theorem sizeIR_scpIR (n src str dst : ℕ) : sizeIR (scpIR n src str dst) = 30 := rfl

/-- **One scattered word**: `M[d] := M[a]`, `ySr := a + 1`, `yDs := d + k`. -/
theorem scpBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {a d k : ℕ} (ha2 : a + 1 < 2 ^ 64)
    (hd : regs ≤ d) (hd2 : d + k < 2 ^ 64) (hds : d < s.M.size)
    (hS : rd s.M ySr = toWord a) (hD : rd s.M yDs = toWord d) (hK : rd s.M yStr = toWord k) :
    rd (semXIR I scpBody s).M d = rd s.M a ∧
    rd (semXIR I scpBody s).M ySr = toWord (a + 1) ∧
    rd (semXIR I scpBody s).M yDs = toWord (d + k) ∧
    (∀ r, r ≠ yV → r ≠ ySr → r ≠ yDs → r ≠ cTmp → r ≠ d → rd (semXIR I scpBody s).M r = rd s.M r) ∧
    Inv (semXIR I scpBody s).M := by
  have hs := hM.1
  simp only [regs] at hs hd
  rw [scpBody, semXIR_seq]
  obtain ⟨l1, l2, hM1⟩ := load_sem I s hM (d := yV) (p := ySr) (by decide) (by decide) hS
    (by (clear * - ha2; omega))
  have z1 := size_sem I (.load yV ySr) s
  generalize semXIR I (.load yV ySr) s = s1 at l1 l2 hM1 z1
  rw [semXIR_seq]
  obtain ⟨c1, c2, hM2⟩ := store_sem I s1 hM1 (p := yDs) (v := yV) (x := d) (by decide) (by decide)
    (by rw [l2 _ (by decide), hD]) (by simp only [regs]; (clear * - hd; omega)) (by (clear * - hd hd2; omega))
    (by (clear * - hds z1; omega))
  have z2 := size_sem I (.store yDs yV) s1
  generalize semXIR I (.store yDs yV) s1 = s2 at c1 c2 hM2 z2
  have hdr : ∀ r, r < regs → r ≠ d := fun r hr => by simp only [regs] at hr; (clear * - hd hd2 hr; omega)
  have e2 : ∀ r, r ≠ yV → r ≠ cTmp → r ≠ d → rd s2.M r = rd s.M r := fun r h1 h2 h3 =>
    (c2 r h3 h2).trans (l2 r h1)
  have h1 : rd s2.M cOne = 1 := hM2.2 0 (by decide)
  refine ⟨?_, ?_, ?_, fun r r1 r2 r3 r4 r5 => ?_, inv_sem I (P := .blk [.op .add ySr ySr cOne,
    .op .add yDs yDs yStr]) (by simp +decide [WF]) hM2⟩
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst, ySr, yDs]; (clear * - hd hd2; omega)), c1, l1]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [ySr]; (clear * - hs z1 z2; omega)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), h1, hS, add_one_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, yDs]; (clear * - hs z1 z2; omega)), rd_set_ne (by decide),
      rd_set_ne (by decide), e2 _ (by decide) (by decide) (hdr _ (by decide)),
      e2 _ (by decide) (by decide) (hdr _ (by decide)), hD, hK, add_toWord]
  · rw [rd_blk_of_not_dst I _ s2 (by simp [Prim.dst]; exact ⟨Ne.symm r2, Ne.symm r3⟩), e2 r r1 r4 r5]

/-- **The scatter loop**: from `ySr = src`, `yDs = dst`, `yStr = str`, `n` words `M[dst + str·i] := M[src + i]`. -/
theorem scpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ} (hs1 : 0 < str)
    (hn : n < 2 ^ 64) (hsrc2 : src + n < 2 ^ 64) (hdst : regs ≤ dst) (hdst2 : dst + str * n < 2 ^ 64)
    (hdsts : ∀ i < n, dst + str * i < s.M.size) (hdisj : ∀ i < n, ∀ i' < n, src + i ≠ dst + str * i')
    (hsrcR : regs ≤ src)
    (hS : rd s.M ySr = toWord src) (hD : rd s.M yDs = toWord dst) (hK : rd s.M yStr = toWord str) :
    (∀ i < n, rd (semXIR I (scpLoop n) s).M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, KeepC r → (∀ i < n, r ≠ dst + str * i) → rd (semXIR I (scpLoop n) s).M r = rd s.M r) ∧
    Inv (semXIR I (scpLoop n) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst hsrcR
  rw [scpLoop, semXIR_seq]
  have hM0 := inv_sem I (P := .blk [.const yN (toWord n)]) (by simp +decide [WF, Prim.dst, yN]) hM
  have n0 : rd (semXIR I (.blk [.const yN (toWord n)]) s).M yN = toWord n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [yN]; (clear * - hs; omega))]
  have k0 : ∀ r, r ≠ yN → rd (semXIR I (.blk [.const yN (toWord n)]) s).M r = rd s.M r :=
    fun r hr => rd_blk_of_not_dst I _ s (by simp [Prim.dst]; exact Ne.symm hr)
  have z0 := size_sem I (.blk [.const yN (toWord n)]) s
  generalize semXIR I (.blk [.const yN (toWord n)]) s = s0 at hM0 n0 k0 z0
  have hmono : ∀ i j, i < j → str * i < str * j := fun i j h => Nat.mul_lt_mul_of_pos_left h hs1
  let P : ℕ → St → Prop := fun j s' => Inv s'.M ∧ s'.M.size = s.M.size ∧
    rd s'.M ySr = toWord (src + j) ∧ rd s'.M yDs = toWord (dst + str * j) ∧
    rd s'.M yStr = toWord str ∧ (∀ i < j, rd s'.M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, KeepC r → (∀ i < j, r ≠ dst + str * i) → rd s'.M r = rd s.M r)
  have hE : ∀ i, i ≠ yC → i ≠ cTmp → rd (entryK yC yN (toWord n) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : P 0 ⟨entryK yC yN (toWord n) s0.M, s0.o⟩ := by
    refine ⟨inv_entryK hM0 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_,
      fun i hi => absurd hi (by (clear * - hi; omega)), fun r hr _ => ?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hS, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE _ (by decide) (by decide), k0 _ (by decide), hK]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hE _ r4 r6, k0 _ r5]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS yC (semXIR I scpBody s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7⟩
    have hsj : dst + str * j + str ≤ dst + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by (clear * - hj; omega))
      rw [Nat.mul_succ] at this; (clear * - this; omega)
    have hdj := hdsts j hj
    obtain ⟨b1, b2, b3, b4, hM'⟩ := scpBody_sem I s' i1 (a := src + j) (d := dst + str * j)
      (k := str) (by (clear * - hsrc2 hj; omega)) (by simp only [regs]; (clear * - hdst; omega))
      (by (clear * - hdst2 hsj; omega)) (by (clear * - hdj i2; omega)) i3 i4 i5
    have hd : ∀ x, x ≠ yC → rd (decS yC (semXIR I scpBody s')).M x =
        rd (semXIR I scpBody s').M x := fun x hx => rd_decS (Ne.symm hx) _
    refine ⟨inv_decS hM' (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_,
      fun i hi => ?_, fun r hr hr2 => ?_⟩
    · rw [hd _ (by decide), b2, Nat.add_assoc]
    · rw [hd _ (by decide), b3, Nat.mul_succ, Nat.add_assoc]
    · rw [hd _ (by decide), b4 _ (by decide) (by decide) (by decide) (by decide)
        (by simp only [yStr] at *; (clear * - hdst; omega)), i5]
    · have hdx : ∀ x, regs ≤ x → x ≠ yC := fun x hx => by simp only [yC, regs] at *; (clear * - hx; omega)
      rw [hd _ (hdx _ (by simp only [regs]; (clear * - hdst; omega)))]
      by_cases hij : i = j
      · subst hij
        rw [b1, i7 _ (keepC_of_regs (show regs ≤ src + i by simp only [regs]; (clear * - hsrcR; omega)))
          (fun i' hi' => hdisj i hj i' (by (clear * - hi' hj; omega)))]
      · have hk := keepC_of_regs (show regs ≤ dst + str * i by simp only [regs]; (clear * - hdst; omega))
        have hne : dst + str * i ≠ dst + str * j := by
          rcases Nat.lt_or_gt_of_ne hij with h | h
          · have := hmono i j h; (clear * - this; omega)
          · have := hmono j i h; (clear * - this; omega)
        rw [b4 _ hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.2 hne, i6 i (by (clear * - hi hij; omega))]
    · obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hr
      rw [hd _ r4, b4 r r1 r2 r3 r6 (hr2 j (by (clear * - hj; omega))),
        i7 r ⟨r1, r2, r3, r4, r5, r6⟩ (fun i hi => hr2 i (by (clear * - hi; omega)))]
  have hfin := loopK_run I scpBody P s0 hM0 (c := yC) (n := yN) (K := n) (by decide) (by decide)
    (by decide) n0 hn h0 hstep
  exact ⟨hfin.2.2.2.2.2.1, fun r hr hr2 => hfin.2.2.2.2.2.2 r hr hr2, hfin.1⟩

/-- **The scatter copy**: `n` words `M[dst + str·i] := M[src + i]`; every other heap cell kept. -/
theorem scpIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {n src str dst : ℕ} (hs1 : 0 < str)
    (hn : n < 2 ^ 64) (hsrc2 : src + n < 2 ^ 64) (hsrcR : regs ≤ src) (hdst : regs ≤ dst)
    (hdst2 : dst + str * n < 2 ^ 64) (hdsts : ∀ i < n, dst + str * i < s.M.size)
    (hdisj : ∀ i < n, ∀ i' < n, src + i ≠ dst + str * i') :
    (∀ i < n, rd (semXIR I (scpIR n src str dst) s).M (dst + str * i) = rd s.M (src + i)) ∧
    (∀ r, regs ≤ r → (∀ i < n, r ≠ dst + str * i) → rd (semXIR I (scpIR n src str dst) s).M r = rd s.M r) ∧
    Inv (semXIR I (scpIR n src str dst) s).M := by
  have hs := hM.1
  simp only [regs] at hs hdst hsrcR
  rw [scpIR, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord src), .const yStr (toWord str), .const yDs (toWord dst)]) :=
    by simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M ySr = toWord src ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yDs = toWord dst ∧
      rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
        .const yDs (toWord dst)]) s).M yStr = toWord str := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; (clear * - s I n src str dst hs z0; omega))) only [rd_set_self, rd_set_ne]
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
      .const yDs (toWord dst)]) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, ySr, yStr, yDs] <;> (clear * - hr; omega)
  generalize semXIR I (.blk [.const ySr (toWord src), .const yStr (toWord str),
    .const yDs (toWord dst)]) s = s0 at hM0 z0 r0 k0
  obtain ⟨a1, a2, a3⟩ := scpLoop_sem I s0 hM0 hs1 hn hsrc2 (by simp only [regs]; (clear * - hdst; omega)) hdst2
    (fun i hi => by rw [z0]; exact hdsts i hi) hdisj (by simp only [regs]; (clear * - hsrcR; omega))
    r0.1 r0.2.1 r0.2.2
  refine ⟨fun i hi => ?_, fun r hr hr2 => ?_, a3⟩
  · rw [a1 i hi, k0 _ (by simp only [regs]; (clear * - hsrcR; omega))]
  · rw [a2 r (keepC_of_regs hr) hr2, k0 r hr]

end Lvm6.X

end ScopeLvm6XGlueCp
