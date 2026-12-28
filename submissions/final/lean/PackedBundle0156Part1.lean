import LvmWhirPathR
import PackedBundle0149
import LvmMPXLayout
import LvmFrontMech
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

section ScopeLvm6XChain
-- lvm6 X2 (part 2): the Fiat–Shamir chain of FORMAT6 v2.3 replayed by season 1's scan (`chainIR`). New;
-- the table, the seed block and the instance follow season 1's `LvmXSComputes`/`LvmXSNodeSem` (`tabEntS`,
-- `sdL`, `tabW_chTabS`, `chainLS_spec`), with V1's schedule walk in place of season 1's.

/-!
# The chain replay at a shape

* **`msgsAux`**: the chain's messages after the seed, one `(π offset, |buf|)` per draw, walking V1's items
  (`FORMAT6.md` §4: scalars, words, caps and nonces are absorbed; openings are not). **`msgsAux_lens`**: the
  query lengths `32 + |buf|` are V1's `fsLensAux`, so the walk is V1's.
* **`msgs6`**: the seed's message first. The seed is taken in form (a) of finding F-X3 (`a₀ ‖ HDR`, the header
  being `π[0, hdrLen)`): FORMAT6 v2.3's `a₀ ‖ c ‖ HDR` is not one slice of the tape (`c` is tape words 0–3,
  `|π|` word 4, `π` from word 5), so season 1's scan cannot match it.
* **`fsQ6`** (the target of position `p`), **`tab6`**, **`sd6`** (`H[0] := q₀`'s word), **`chain6`**.
* **`tabW6`**, **`chain6_sem`**: under the static facts `ChainOK6` (decided at `P18`, `chainOK6_P18` (in `Lvm6P18Park` since INT11)) the scan's
  answers are the first-match chain's. **`cost_chain6`**: the exact cost.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X

/-! ## The messages -/

/-- **The chain's messages** of a schedule from π offset `o`, the buffer holding `b` bytes (it is `π[o − b, o)`):
one `(offset, length)` per draw. -/
def msgsAux (L : List V.Lev) : List V.Item → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .E k :: r, o, b => msgsAux L r (o + 16 * k) (b + 16 * k)
  | .K k :: r, o, b => msgsAux L r (o + 8 * k) (b + 8 * k)
  | .cap i :: r, o, b => msgsAux L r (o + 32 * 2 ^ (L.getD i default).lv) (b + 32 * 2 ^ (L.getD i default).lv)
  | .G _ :: r, o, b => (o - b, b + 8) :: msgsAux L r (o + 8) 0
  | .D 0 :: r, o, b => msgsAux L r o b
  | .D (k + 1) :: r, o, b => (o - b, b) :: List.replicate k (o, 0) ++ msgsAux L r o 0
  | .B :: r, o, b => (o - b, b) :: msgsAux L r o 0
  | .pos i _ :: r, o, b =>
    (o - b, b + 8) :: List.replicate ((L.getD i default).draws - 1) (o + 8, 0) ++ msgsAux L r (o + 8) 0
  | .open i :: r, o, b =>
    msgsAux L r (o + (L.getD i default).t * ((L.getD i default).lb + 32 * (L.getD i default).path)) b

/-- **The seed's message**, form (a) of F-X3: the header `π[0, hdrLen)`. -/
def seedMsg6 (sh : Shape) : ℕ × ℕ := (0, hdrLen sh)

/-! ## The table and the seed block -/

/-- `q₀`'s packed word (FORMAT6 §3: `"lvm6/1"`, 0). -/
def q06W : Word := toWord (ofLE V.q06)

/-- **The seed block**: `H[0] := q₀`'s word. -/
def sd6 : XIR := .seq (.blk [.const rAd4 (toWord hB), .const rKd q06W]) (.store rAd4 rKd)

theorem q06W_eq : (packBytes (Lvm.FS.toQ V.q06).data.toList).getD 0 0 = q06W := by decide

theorem wf_sd6 : WF sd6 := by
  refine ⟨fun p hp => ?_, show rAd4 ≠ cTmp by decide⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl <;> simp only [Prim.dst, rAd4, rKd] <;> omega

theorem nw_sd6 (r : ℕ) (h1 : r ≠ rAd4) (h2 : r ≠ rKd) (h3 : r ≠ cTmp) : ¬ Writes sd6 r := by
  rintro (⟨p, hp, he⟩ | he)
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1 he.symm
    · exact h2 he.symm
  · exact h3 he

theorem seedOK_sd6 (I : Array Word) : SeedOK sd6 I (Lvm.FS.toQ V.q06) := by
  refine ⟨wf_sd6, nw_sd6 _ (by decide) (by decide) (by decide), fun s hM hsz => ?_⟩
  rw [show sd6 = .seq (.blk [.const rAd4 (toWord hB), .const rKd q06W]) (.store rAd4 rKd) from rfl,
    semXIR_seq]
  have hs := hM.1
  simp only [regs] at hs
  have hM1 : Inv (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M := inv_sem I wf_sd6.1 hM
  have a1 : rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M rAd4 = toWord hB := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_ne (by decide), rd_set_self (by simp only [size_set, rAd4]; omega)]
  have k1 : rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M rKd = q06W := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [size_set, rKd]; omega)]
  have f1 : ∀ i, i ≠ rAd4 → i ≠ rKd →
      rd (semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s).M i = rd s.M i :=
    fun i h1 h2 => rd_runPrims_of_not_writes (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · exact Ne.symm h1
      · exact Ne.symm h2) _
  have z1 := size_sem I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s
  generalize semXIR I (.blk [.const rAd4 (toWord hB), .const rKd q06W]) s = s1 at hM1 a1 k1 f1 z1
  have hB' : hB < s1.M.size := by rw [z1]; simp only [hB_eq, chEnd] at hsz ⊢; omega
  have st : ∀ i, i ≠ cTmp → rd (storeM s1.M rAd4 rKd) i = if i = hB then rd s1.M rKd else rd s1.M i :=
    fun i hi => rd_storeM hM1 a1 (by simp only [hB_eq, regs]; omega) (by simp only [hB_eq]; omega)
      hB' (by decide) (by decide) hi
  have e8 : semXIR I (.store rAd4 rKd) s1 = ⟨storeM s1.M rAd4 rKd, s1.o⟩ := rfl
  rw [e8]
  refine ⟨?_, ?_, fun y hy hy' => ?_⟩
  · rw [st _ (by simp only [hB_eq, cTmp]; omega), if_pos rfl, k1, q06W_eq]
  · rw [st _ (by decide), if_neg (by simp only [hB_eq, rCn5]; omega), f1 _ (by decide) (by decide)]
  · simp only [regs] at hy
    rw [st _ (by simp only [cTmp]; omega), if_neg (by omega),
      f1 _ (by simp only [rAd4]; omega) (by simp only [rKd]; omega)]

end Lvm6.X

end ScopeLvm6XChain

section ScopeLvm6FSGroup
-- lvm6 F1: the v6 group rule (`FORMAT6.md` v2 §4; `MB-decision.md` §6 `e2SampleN`, written once):
-- one nonce, a ground draw with its proof of work, further draws; its doom rule and its escape.

/-!
# Ground groups `G(g), D(k)`

In the verifier language (season 1's `VerifierProgram`, where a sample is a 24-byte challenge `c : E`
whose lanes 0–1 are the `E2` value and whose lane 2 is the proof-of-work lane):

* **`grp6 g k`**: the nonce (one read, absorbed last), the ground draw `c₀` with `require (powOK g c₀)`,
  then `k` further draws `c₁ … c_k` (empty buffer); it returns the `k + 1` values `e2OfE cᵢ`.
* **`grpEsc g k P`**: the joint probability, over the `k + 1` uniform draws, that the ground draw's
  proof of work passes and `P` holds of the values. Only the ground draw carries the work, so a group
  of `k + 1` draws costs one nonce and is priced once (`MB-decision.md` §7 risk 2).
* **`doomGrp6`**: the doom rule of a group, from `Doomed C A` to `Doomed C (A' ys)`: if every candidate
  not alive becomes alive with joint probability `≤ e`, the group's escape is `≤ L₀·e`; lead `0` (the
  nonce is a move), the boundary after the nonce at `L₀·e + T ≤ εmax`. It is `Spec.ofNoMove` on the
  draws (no prover move inside a group) after `doomRead`.
* **`grpEsc_sz`** (via `avgN_eq_sum`, `grpEsc_eq_card`, `card_grp_le`): Schwartz–Zippel with
  grinding: a nonzero polynomial in the `k + 1` values of total
  degree `≤ d` vanishes with joint probability `≤ errG g d = 2^-g · d / 2^128`.
* **`doomSep6`**: a bind draw `B` (v2.2) keeps doom at escape `0`.
* **`grp6_eq`**: `grp6 g k` is `e2Sample g` followed by `k` draws (WP K1's `gPoint` body).
* **`errG_le_εI`**: a group PARAM admits (`8c ≤ 7·2^g`) has `errG g c ≤ εI = 7·2^-131`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V
open scoped ENNReal NNReal

/-! ## The programs -/

section Prog

variable {α : Type}

/-- `n` draws, passed to `f` in order. -/
def drawN : ℕ → (List E → VerifierProgram α) → VerifierProgram α
  | 0, f => f []
  | n + 1, f => .sample fun c ↦ drawN n fun cs ↦ f (c :: cs)

end Prog

/-- **The draws of a group**: the ground draw and its proof of work, then `k` further draws. -/
def draws6 (g k : ℕ) : VerifierProgram (List E2) :=
  .sample fun c ↦ if powOK g c then drawN k (fun cs ↦ .ret (e2OfE c :: cs.map e2OfE)) else .fail

/-- **A ground group** `G(g), D(k)`: the nonce, then the draws. -/
def grp6 (g k : ℕ) : VerifierProgram (List E2) := VerifierProgram.readScalar >>= fun _ ↦ draws6 g k

/-! ## The same group in `e2Sample` form (WP K1's `gPoint` shape) -/

/-- `n` further draws, one at a time (the shape of WP K1's `dDraws`). -/
def drawsE2 : ℕ → VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 => (VerifierProgram.sampleChallenge >>= fun c ↦ pure (e2OfE c)) >>= fun x ↦
      drawsE2 n >>= fun xs ↦ pure (x :: xs)

theorem bind_assoc6 {α β γ : Type} (m : VerifierProgram α) (f : α → VerifierProgram β)
    (h : β → VerifierProgram γ) : (m.bind f).bind h = m.bind fun a ↦ (f a).bind h := by
  induction m with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit ht w k ih => exact congrArg (VerifierProgram.commit ht w) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

theorem drawN_eq {β : Type} (f : List E2 → VerifierProgram β) :
    ∀ k, drawN k (fun cs ↦ f (cs.map e2OfE)) = (drawsE2 k).bind f
  | 0 => rfl
  | k + 1 => by
    show VerifierProgram.sample _ = VerifierProgram.sample _
    congr 1; funext c
    show drawN k (fun cs ↦ f ((c :: cs).map e2OfE)) =
      ((drawsE2 k).bind fun xs ↦ VerifierProgram.ret (e2OfE c :: xs)).bind f
    rw [bind_assoc6]
    exact drawN_eq (fun xs ↦ f (e2OfE c :: xs)) k

/-- **`grp6` is the group in `e2Sample` form**: the nonce, the ground draw with its proof of work
(`e2Sample g`), then `k` further draws. WP K1's `gPoint g k` has this body, so its specification is
`doomGrp6` through this equation. -/
theorem grp6_eq (g k : ℕ) :
    grp6 g k = e2Sample g >>= fun c ↦ drawsE2 k >>= fun cs ↦ pure (c :: cs) := by
  show VerifierProgram.read _ = VerifierProgram.read _
  congr 1; funext x
  show VerifierProgram.sample _ = VerifierProgram.sample _
  congr 1; funext c
  show _ = ((if powOK g c then VerifierProgram.ret () else VerifierProgram.fail).bind
      fun _ ↦ VerifierProgram.ret (e2OfE c)).bind fun c' ↦
        (drawsE2 k).bind fun cs ↦ VerifierProgram.ret (c' :: cs)
  by_cases hp : powOK g c
  · simp only [hp, ↓reduceIte]
    exact drawN_eq (fun cs ↦ VerifierProgram.ret (e2OfE c :: cs)) k
  · simp only [hp, ↓reduceIte]
    rfl

/-! ## No proof of work, no move inside a group -/

namespace VerifierProgram

variable {α : Type}

/-- A program of draws, rejections and returns only. -/
def NoMove : LeanVM.Protocol.Compile.VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .sample k => ∀ c, NoMove (k c)
  | _ => False

theorem NoMove.after {p q : LeanVM.Protocol.Compile.VerifierProgram α} (hp : NoMove p) {l : List Ev}
    (h : p.after l = some q) : NoMove q := by
  induction l generalizing p with
  | nil => cases p <;> (cases h; exact hp)
  | cons e es ih =>
    cases p <;> cases e <;> simp only [LeanVM.Protocol.Compile.VerifierProgram.after,
      reduceCtorEq] at h
    all_goals first
      | exact ih (hp _) h
      | exact hp.elim

theorem NoMove.not_isMove {p : LeanVM.Protocol.Compile.VerifierProgram α} (hp : NoMove p) :
    ¬ p.IsMove := by
  cases p <;> simp_all [NoMove, LeanVM.Protocol.Compile.VerifierProgram.IsMove]

end VerifierProgram

open VerifierProgram in
theorem noMove_drawN {α : Type} {f : List E → LeanVM.Protocol.Compile.VerifierProgram α}
    (hf : ∀ cs, NoMove (f cs)) : ∀ n, NoMove (drawN n f)
  | 0 => hf []
  | n + 1 => fun c ↦ noMove_drawN (fun cs ↦ hf (c :: cs)) n

open VerifierProgram in
theorem noMove_draws6 (g k : ℕ) : NoMove (draws6 g k) := fun c ↦ by
  by_cases h : powOK g c
  · simp only [h, ite_true]; exact noMove_drawN (f := fun cs ↦ .ret (e2OfE c :: cs.map e2OfE))
      (fun _ ↦ trivial) k
  · simp only [h, ite_false]; trivial

/-! ## Averages over several draws -/

/-- The average over `n` uniform draws. -/
noncomputable def avgN : ℕ → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n + 1, f => avgE fun c ↦ avgN n fun cs ↦ f (c :: cs)

/-- **The escape of a group** for the event `P` on its values: the ground draw's proof of work passes
and `P` holds, jointly over the `k + 1` draws. -/
noncomputable def grpEsc (g k : ℕ) (P : List E2 → Prop) : ℝ≥0∞ :=
  avgE fun c ↦ if powOK g c then avgN k (fun cs ↦ indE (P (e2OfE c :: cs.map e2OfE))) else 0

theorem avgN_mono {n : ℕ} {f f' : List E → ℝ≥0∞} (h : ∀ cs, cs.length = n → f cs ≤ f' cs) :
    avgN n f ≤ avgN n f' := by
  induction n generalizing f f' with
  | zero => exact h [] rfl
  | succ n ih =>
    exact avgE_mono fun c ↦ ih fun cs hcs ↦ h (c :: cs) (by simp [hcs])

theorem avgE_finsetSum {ι : Type} (s : Finset ι) (f : ι → E → ℝ≥0∞) :
    avgE (fun c ↦ ∑ i ∈ s, f i c) = ∑ i ∈ s, avgE (f i) := by
  simp only [avgE]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem avgN_finsetSum {ι : Type} (s : Finset ι) :
    ∀ (n : ℕ) (f : ι → List E → ℝ≥0∞), avgN n (fun cs ↦ ∑ i ∈ s, f i cs) = ∑ i ∈ s, avgN n (f i)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [avgN]
    rw [← avgE_finsetSum]
    congr 1; funext c
    exact avgN_finsetSum s n (fun i cs ↦ f i (c :: cs))

/-! ## The escape of the draws -/

section Esc

variable {α : Type}

theorem retExp_drawN (G : α → List Ev → ℝ≥0∞) (h₀ : List Ev) :
    ∀ (n : ℕ) (f : List E → LeanVM.Protocol.Compile.VerifierProgram α) (l : List Ev),
      LeanVM.Protocol.Compile.VerifierProgram.retExp G h₀ l (drawN n f) =
        avgN n (fun cs ↦ LeanVM.Protocol.Compile.VerifierProgram.retExp G h₀
          (l ++ cs.map Ev.sample) (f cs))
  | 0, f, l => by simp [drawN, avgN]
  | n + 1, f, l => by
    simp only [drawN, avgN, LeanVM.Protocol.Compile.VerifierProgram.retExp, avgE]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [retExp_drawN G h₀ n]
    congr 1; funext cs
    simp [List.append_assoc]

theorem commits_map_sample (cs : List E) : commits (cs.map Ev.sample) = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [commits] using ih

end Esc

section Doom

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

open Classical in
/-- The escape of the draws from `Doomed C A`: `L₀` times the per-candidate joint escape. -/
theorem escRet_draws6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ} (A : β → Prop)
    (A' : List E2 → β → Prop) (e : ℝ≥0∞) (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e)
    (h₀ : List Ev) (hd : Doomed C A h₀) :
    LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6 g k) ≤ L₀ * e := by
  have hfin : (C h₀).Finite := Set.toFinite _
  set S := hfin.toFinset
  have hS : (S.card : ℝ≥0∞) ≤ L₀ := by
    have := hcard h₀
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  -- pointwise: a return outside the postcondition makes some candidate alive
  have hpt : ∀ (c : E) (cs : List E), cs.length = k →
      (if (e2OfE c :: cs.map e2OfE).length = k + 1 ∧
          Doomed C (A' (e2OfE c :: cs.map e2OfE)) (h₀ ++ ([] ++ [Ev.sample c] ++ cs.map Ev.sample))
        then (0 : ℝ≥0∞) else 1) ≤ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q) := by
    intro c cs hcs
    split_ifs with hp
    · exact zero_le
    · have hl : (e2OfE c :: cs.map e2OfE).length = k + 1 := by simp [hcs]
      have hcm : commits ([] ++ [Ev.sample c] ++ cs.map Ev.sample) = [] := by
        simpa [commits] using commits_map_sample cs
      rw [Doomed.append hst hcm] at hp
      have : ¬ Doomed C (A' (e2OfE c :: cs.map e2OfE)) h₀ := fun h ↦ hp ⟨hl, h⟩
      simp only [Doomed, not_forall, not_not] at this
      obtain ⟨q, hq, ha⟩ := this
      have hqS : q ∈ S := hfin.mem_toFinset.mpr hq
      calc (1 : ℝ≥0∞) = indE (A' (e2OfE c :: cs.map e2OfE) q) := by simp [indE, ha]
        _ ≤ _ := Finset.single_le_sum (f := fun q ↦ indE (A' (e2OfE c :: cs.map e2OfE) q))
            (fun _ _ ↦ zero_le) hqS
  -- the escape as an average over the draws
  have hstep : LeanVM.Protocol.Compile.VerifierProgram.escRet
      (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) h₀ [] (draws6 g k) ≤
      avgE fun c ↦ if powOK g c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0 := by
    simp only [LeanVM.Protocol.Compile.VerifierProgram.escRet, draws6,
      LeanVM.Protocol.Compile.VerifierProgram.retExp, avgE]
    gcongr with c
    split_ifs with hw
    · rw [retExp_drawN]
      refine avgN_mono fun cs hcs ↦ ?_
      simp only [LeanVM.Protocol.Compile.VerifierProgram.retExp]
      convert hpt c cs hcs
    · simp [LeanVM.Protocol.Compile.VerifierProgram.retExp]
  refine hstep.trans ?_
  have hsum : (avgE fun c ↦ if powOK g c then
      avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
      ∑ q ∈ S, grpEsc g k (fun ys ↦ A' ys q) := by
    have hfun : (fun c ↦ if powOK g c then
        avgN k (fun cs ↦ ∑ q ∈ S, indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) =
        fun c ↦ ∑ q ∈ S, (if powOK g c then
          avgN k (fun cs ↦ indE (A' (e2OfE c :: cs.map e2OfE) q)) else 0) := by
      funext c; split_ifs <;> simp [avgN_finsetSum]
    rw [hfun, avgE_finsetSum]
    rfl
  rw [hsum]
  calc ∑ q ∈ S, grpEsc g k (fun ys ↦ A' ys q) ≤ ∑ _q ∈ S, e :=
        Finset.sum_le_sum fun q hq ↦ hesc q (hd q (hfin.mem_toFinset.mp hq))
    _ = S.card * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L₀ * e := by gcongr

/-- The draws' specification (`Spec.ofNoMove`). -/
noncomputable def doomDraws6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    Spec (draws6 g k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax
      (L₀ * e + T) T :=
  Spec.ofNoMove (fun _ ha ↦ VerifierProgram.NoMove.not_isMove
      (VerifierProgram.NoMove.after (noMove_draws6 g k) ha))
    ((le_self_add.trans he).trans_lt hε)
    (fun h₀ hd ↦ escRet_draws6 hst hcard A A' e hesc h₀ hd)

/-- **The doom rule of a ground group** `G(g), D(k)`: from doom of `A` to doom of `A' ys` at the
group's values `ys`, when each candidate not alive becomes alive with joint probability `≤ e`
(`grpEsc`). Lead `0` (the nonce is a move); the group is `L₀ · e + T ≤ εmax`. -/
noncomputable def doomGrp6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g k : ℕ}
    (A : β → Prop) (A' : List E2 → β → Prop) (e : ℝ≥0∞)
    (hesc : ∀ q, ¬ A q → grpEsc g k (fun ys ↦ A' ys q) ≤ e) (hε : εmax < 1)
    (he : (L₀ : ℝ≥0∞) * e + T ≤ εmax) :
    Spec (grp6 g k) (Doomed C A) (fun ys h ↦ ys.length = k + 1 ∧ Doomed C (A' ys) h) εmax 0 T :=
  (doomRead hst A he).bind' fun _ ↦ doomDraws6 hst hcard A A' e hesc hε he

/-- **A bind draw** `B` (`FORMAT6.md` v2.2 §4: one draw, value and PoW lane discarded; season 1's
`e2Sep`) keeps doom with escape `0`: the lead is the follower's. -/
noncomputable def doomSep6 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (A : β → Prop) :
    Spec e2Sep (Doomed C A) (fun _ h ↦ Doomed C A h) εmax T T :=
  ((doomSample (εmax := εmax) (T := T) hst hcard A (fun _ ↦ A) 0
      (fun q hq ↦ by simp [indE, hq, avgE])).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (by simp) le_rfl).bind' fun _ ↦ Spec.ret (Post := fun _ h ↦ Doomed C A h) ()

end Doom

/-! ## Schwartz–Zippel with grinding -/

section SZ

open LeanVM.Protocol Finset

theorem card_K6 : Fintype.card K = 2 ^ 64 := by
  rw [Fintype.card_congr BF64.equivFin, Fintype.card_fin]

theorem avgN_eq_sum : ∀ (n : ℕ) (f : List E → ℝ≥0∞),
    avgN n f = (∑ v : Fin n → E, f (List.ofFn v)) * ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹
  | 0, f => by simp [avgN]
  | n + 1, f => by
    have ih : ∀ c : E, avgN n (fun cs ↦ f (c :: cs)) =
        (∑ v : Fin n → E, f (c :: List.ofFn v)) * ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹ :=
      fun c ↦ avgN_eq_sum n _
    simp only [avgN, avgE, ih]
    rw [← Finset.sum_mul, ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ E).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ', ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring

open Classical in
theorem grpEsc_eq_card (g k : ℕ) (P : List E2 → Prop) :
    grpEsc g k P = ((univ.filter fun w : Fin (k + 1) → E ↦
      powOK g (w 0) ∧ P (List.ofFn fun i ↦ e2OfE (w i))).card : ℝ≥0∞) *
      ((Fintype.card E : ℝ≥0∞) ^ (k + 1))⁻¹ := by
  rw [Finset.card_filter, Nat.cast_sum, ← (Fin.consEquiv fun _ : Fin (k + 1) ↦ E).sum_comp,
    Fintype.sum_prod_type, pow_succ', ENNReal.mul_inv
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) (Or.inl (ENNReal.natCast_ne_top _)),
    grpEsc, avgE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [avgN_eq_sum, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, List.ofFn_succ,
    Fin.cons_succ, List.map_ofFn, Function.comp_def]
  split_ifs with hw
  · simp only [hw, true_and, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hP : P (e2OfE c :: List.ofFn fun i ↦ e2OfE (v i)) <;> simp [indE, hP]
  · simp [hw]

/-- The draws of a group as their `E2` values and their PoW lanes. -/
def splitEquiv (k : ℕ) : (Fin (k + 1) → E) ≃ (Fin (k + 1) → E2) × (Fin (k + 1) → K) :=
  (Equiv.arrowCongr (Equiv.refl _) eSplit).trans
    (Equiv.arrowProdEquivProdArrow _ (fun _ ↦ E2) (fun _ ↦ K))

theorem splitEquiv_symm_fst (k : ℕ) (y : Fin (k + 1) → E2) (z : Fin (k + 1) → K) (i : Fin (k + 1)) :
    e2OfE ((splitEquiv k).symm (y, z) i) = y i :=
  congrArg Prod.fst (eSplit.apply_symm_apply (y i, z i))

theorem splitEquiv_symm_snd (k : ℕ) (y : Fin (k + 1) → E2) (z : Fin (k + 1) → K) (i : Fin (k + 1)) :
    ((splitEquiv k).symm (y, z) i).limb 2 = z i :=
  congrArg Prod.snd (eSplit.apply_symm_apply (y i, z i))

end SZ

end Lvm6

end ScopeLvm6FSGroup

section ScopeLvmE2VZero
-- New for lvm2 S1 (E2-F, E2F-V): the multilinear zero test at `E2` (`LvmKeccakCandidate`'s `foldT`/`ZeroOn`
-- and `LvmKeccakCallerRing`'s `zeroSpec`), generic in the field where the algebra allows, its coordinates
-- ground challenges (`coordG`) at `errG g 1` each.

/-!
# The zero test at `E2`

* `foldTF δ acc v`: the table `δ` with its first `|acc|` coordinates bound to `acc` (`foldT`);
  `ZeroOnF δ acc n`: its extension on `n` bits is zero part-way (`ZeroOn`); `foldTF_snoc`,
  `zeroOnF_nil`, `zeroOnF_full` (any field `F`);
* `zeroOnF_affine`: a part-way extension that is not zero gives a nonzero affine polynomial vanishing
  at every coordinate that makes the next one zero (any field `F`);
* `zeroOnG_escape`: at `E2`, an accepted ground challenge makes it zero with probability `≤ errG g 1`;
* **`zeroSpecE2`** (the twin of `zeroSpec`): `m + 1 ≤ n` ground coordinates (`e2Samples g (m + 1)`),
  from doom of `ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R`; lead `0`, each group
  `L₀ · errG g 1 + T ≤ εmax`.
-/

set_option autoImplicit false

namespace Lvm.E2V

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Polynomial Finset
open scoped ENNReal

section Field

variable {F : Type} [Field F]

/-- The table `δ` with its first `|acc|` coordinates bound to `acc`, at the remaining index `v`. -/
def foldTF (δ : ℕ → F) (acc : List F) (v : ℕ) : F :=
  ∑ w ∈ range (2 ^ acc.length), eqAtF acc w * δ (w + 2 ^ acc.length * v)

/-- The multilinear extension of `δ` on `n` bits, its first coordinates bound to `acc`, is
identically zero. -/
def ZeroOnF (δ : ℕ → F) (acc : List F) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldTF δ acc v = 0

theorem foldTF_nil (δ : ℕ → F) (v : ℕ) : foldTF δ [] v = δ v := by simp [foldTF]

theorem foldTF_snoc (δ : ℕ → F) (acc : List F) (c : F) (v : ℕ) :
    foldTF δ (acc ++ [c]) v = (1 + c) * foldTF δ acc (2 * v) + c * foldTF δ acc (2 * v + 1) := by
  unfold foldTF
  rw [List.length_append, List.length_singleton, pow_succ, sum_range_mulW (2 ^ acc.length) 2,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.mul_sum,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    rw [show w + 2 ^ acc.length * 0 + 2 ^ acc.length * 2 * v = w + 2 ^ acc.length * (2 * v) by ring,
      Nat.mul_zero, Nat.add_zero, eqAtF_append, Nat.div_eq_of_lt hw', eqAtF_succ, eqAtF_nil]
    norm_num
    ring
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw' := Finset.mem_range.1 hw
    have hd : (w + 2 ^ acc.length * 1) / 2 ^ acc.length = 1 := by
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hw', zero_add]
    rw [show w + 2 ^ acc.length * 1 + 2 ^ acc.length * 2 * v =
      w + 2 ^ acc.length * (2 * v + 1) by ring, eqAtF_append, hd,
      eqAtF_mod acc (w + 2 ^ acc.length * 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw',
      eqAtF_succ, eqAtF_nil]
    norm_num
    ring

theorem zeroOnF_nil (δ : ℕ → F) (n : ℕ) : ZeroOnF δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOnF, foldTF_nil]

theorem zeroOnF_full (δ : ℕ → F) {acc : List F} {n : ℕ} (h : acc.length = n) :
    ZeroOnF δ acc n ↔ ∑ w ∈ range (2 ^ n), eqAtF acc w * δ w = 0 := by
  rw [ZeroOnF, h, Nat.sub_self]
  simp [foldTF, h]

/-- **A nonzero part-way extension**: a nonzero polynomial of degree `≤ 1` vanishes at every
coordinate `c` that makes the next part-way extension zero. -/
theorem zeroOnF_affine (δ : ℕ → F) {n : ℕ} {acc : List F} (hacc : acc.length < n)
    (hne : ¬ ZeroOnF δ acc n) :
    ∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ 1 ∧ ∀ c, ZeroOnF δ (acc ++ [c]) n → p.eval c = 0 := by
  obtain ⟨v, hv, hfv⟩ : ∃ v < 2 ^ (n - acc.length), foldTF δ acc v ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc hacc v; omega)
  have hv2 : v / 2 < 2 ^ (n - (acc.length + 1)) := by
    rw [hm, pow_succ] at hv; (clear * - v n F acc hv; omega)
  set a0 := foldTF δ acc (2 * (v / 2))
  set a1 := foldTF δ acc (2 * (v / 2) + 1)
  have hpair : ¬ (a0 = 0 ∧ a1 = 0) := by
    rintro ⟨h0, h1⟩
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv0
    · exact hfv (by rw [show v = 2 * (v / 2) by (clear * - v F n acc hv0; omega)]; exact h0)
    · exact hfv (by rw [show v = 2 * (v / 2) + 1 by (clear * - v F n acc hv0; omega)]; exact h1)
  refine ⟨C a0 + C (a0 + a1) * X, ?_, ?_, fun c hc ↦ ?_⟩
  · intro he
    refine hpair ⟨?_, ?_⟩
    · have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    · have h0 : a0 = 0 := by have := congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
      have := congrArg (AddMonoidAlgebra.coeff · 1) he
      simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, one_ne_zero, ite_false,
        coeff_zero] at this
      rw [h0] at this
      simpa using this
  · exact natDegree_add_le_of_degree_le ((natDegree_C _).trans_le (by norm_num))
      ((natDegree_C_mul_le _ _).trans (by simp))
  · have := hc (v / 2) (by rw [List.length_append, List.length_singleton]; exact hv2)
    rw [foldTF_snoc] at this
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [← this]
    ring

end Field

/-! ## At `E2` -/

/-- **The zero test's escape at `E2`**: an accepted ground challenge makes a nonzero part-way
extension zero with probability `≤ errG g 1`. -/
theorem zeroOnG_escape {g : ℕ} (hg : g ≤ 64) (δ : ℕ → E2) {n : ℕ} {acc : List E2}
    (hacc : acc.length < n) (hne : ¬ ZeroOnF δ acc n) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroOnF δ (acc ++ [e2OfE c]) n)) ≤ errG g 1 := by
  obtain ⟨p, hp0, hp1, hp⟩ := zeroOnF_affine δ hacc hne
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape hg hp0 (q := 0) hp1 (by simp))
  rw [eval_zero]
  exact hp _ hc.2

/-- The zero test's alive predicate: at most `n` coordinates, the part-way extension zero, and `R`. -/
def ZeroAliveF {β : Type} (δ : β → ℕ → E2) (R : β → Prop) (n : ℕ) (acc : List E2) (q : β) : Prop :=
  acc.length ≤ n ∧ ZeroOnF (δ q) acc n ∧ R q

/-- **A zero-test coordinate's escape at `E2`**, carrying `R`. -/
theorem zeroAliveG_escape {g : ℕ} (hg : g ≤ 64) {β : Type} (δ : β → ℕ → E2) (R : β → Prop)
    (n : ℕ) (acc : List E2) (q : β) (hq : ¬ ZeroAliveF δ R n acc q) :
    avgE (fun c ↦ indE (powOK g c ∧ ZeroAliveF δ R n (acc ++ [e2OfE c]) q)) ≤ errG g 1 := by
  by_cases hl : acc.length < n
  · by_cases hR : R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, hc.2.2.1⟩).trans
        (zeroOnG_escape hg (δ q) hl fun hz ↦ hq ⟨hl.le, hz, hR⟩)
    · exact (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ hR h.2.2.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · refine (avgE_mono fun c ↦ indE_mono (q := False) fun h ↦ ?_).trans
      ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
    have := h.2.1
    rw [List.length_append, List.length_singleton] at this
    (clear * - g n acc hl this; omega)

variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}

/-- **`m + 1 ≤ n` zero-test coordinates at `E2`** (the twin of `zeroSpec`), carrying `R`: from doom of
`ZeroOnF δ [] n ∧ R` to doom of `ZeroOnF δ pt n ∧ R` at the `m + 1` ground challenges `pt`. Lead `0`
(every challenge follows its nonce); each group `L₀ · errG g 1 + T ≤ εmax`. -/
noncomputable def zeroSpecE2 (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) {g : ℕ}
    (hg : g ≤ 64) (δ : β → ℕ → E2) (R : β → Prop) {n m : ℕ} (hm : m + 1 ≤ n)
    (he : (L₀ : ℝ≥0∞) * errG g 1 + T ≤ εmax) :
    Spec (e2Samples g (m + 1)) (Doomed C (fun q ↦ ZeroOnF (δ q) [] n ∧ R q))
      (fun pt hist ↦ pt.length = m + 1 ∧ Doomed C (fun q ↦ ZeroOnF (δ q) pt n ∧ R q) hist)
      εmax 0 T :=
  (coordGSpec hst hcard (ZeroAliveF δ R n) (errG g 1)
      (fun acc q hq ↦ zeroAliveG_escape hg δ R n acc q hq) he m []).mono
    (fun _ hd ↦ Doomed.mono hd fun _ ⟨_, hz, hR⟩ ↦ ⟨hz, hR⟩)
    (fun pt _ ⟨hl, hd⟩ ↦ ⟨hl, Doomed.mono hd fun _ ⟨hz, hR⟩ ↦
      ⟨by rw [List.nil_append, hl]; exact hm, by rwa [List.nil_append], hR⟩⟩)
    le_rfl le_rfl le_rfl

end Lvm.E2V

end ScopeLvmE2VZero
