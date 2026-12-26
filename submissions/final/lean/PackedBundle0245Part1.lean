import SmallCapsWordMap
import PackedBundle0237
import PackedBundle0240Part1
import Lvm6WhirProg
import LvmQSigPre
import LvmSelfEval
import PackedBundle0138Part1
import PackedBundle0128Part1
import PackedBundle0171Part2

section ScopeSmallCapsQInputs



set_option autoImplicit false
set_option maxRecDepth 16000

namespace Multiproof.SmallCaps

open Lvm Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep

theorem outsideBool {i : Nat} (h : outsideOpenings i = true) :
    ∀ o ∈ opensTabP17, ¬inside o i := by
  simp only [outsideOpenings, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
  intro o ho
  simp only [opensConcrete, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem assn_unchanged {i : Nat} (hi : i < planP17.length) (h : outsideOpenings i = true) :
    eLane6 signedPlan i = eLane6 planP17 i ∧ ansLane6 signedPlan i = ansLane6 planP17 i := by
  have outside := outsideBool h
  have eq : eLane6 signedPlan i = eLane6 planP17 i :=
    (congrArg (fun x => x/8) (outsideOffset_agree hi.le outside)).symm
  have entry := (signedSameEntry i hi).2
  rw [toSigned_outside outside] at entry
  exact ⟨eq, by simp only [ansLane6, eq, entry]⟩

def tableSpec (P : List PE6) : List (Nat × Nat × Nat) :=
  P.zipIdx.filterMap fun (e, i) =>
    match e.k with
    | .fs st _ => some (i,st,e.len)
    | .seed => some (i,0,e.len)
    | _ => none

theorem tableSpec_shared : tableSpec signedPlan = tableSpec planP17 := by decide +kernel

theorem tableSpec_outside : (tableSpec planP17).all (fun (i, st, _) =>
    decide (i < 3263 ∧ st < 3263) && outsideOpenings i && outsideOpenings st) = true := by
  decide +kernel

def tableLanes (P : List PE6) (lay : Layout6) (r : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (lay.sb+eLane6 P r.1, lay.sb+ansLane6 P r.2.1, r.2.2)

theorem tableEntries_decompose (P : List PE6) (lay : Layout6) :
    qltEntries6 P lay = [(lay.sb,lay.sb+1,Lvm.QLink.lane0C),(lay.sb+1,lay.sb+2,lane1C6)] ++
    (tableSpec P).map (tableLanes P lay) ++
    (List.range (17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P/8)).map (fun k =>
      let q := hashedLen6 P/8+k
      (lay.sb+q,lay.sb+q+1,Lvm.QLink.padLane (hashedLen6 P) q)) := by
  unfold qltEntries6 tableSpec
  rw [List.map_filterMap]
  congr 2
  apply List.filterMap_congr
  rintro ⟨e, i⟩ _
  cases h : e.k <;> simp only [h, tableLanes, Option.map_some, Option.map_none]

theorem table_kept : qltData6 physicalPlan lay6 = qltData6 P6 lay6 := by
  have rawGeom : hashedLen6 planP17 = 401688 := by decide +kernel
  change qltData6 physicalPlan lay6 = qltData6 (planOf P17) lay6
  rw [physicalPlan_eq, planOf_P17_eq]
  have maps : (tableSpec planP17).map (tableLanes signedPlan lay6) =
      (tableSpec planP17).map (tableLanes planP17 lay6) := by
    apply List.map_congr_left
    intro r hr
    obtain ⟨i, st, n⟩ := r
    have hit := List.all_eq_true.mp tableSpec_outside _ hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    obtain ⟨⟨⟨hi, hs⟩, first⟩, prior⟩ := hit
    rw [← rawCount] at hi hs
    simp only [tableLanes, (assn_unchanged hi first).1, (assn_unchanged hs prior).2]
  have eq : qltEntries6 signedPlan lay6 = qltEntries6 planP17 lay6 := by
    rw [tableEntries_decompose, tableEntries_decompose, signedGeometry, rawGeom, tableSpec_shared, maps]
  simp only [qltData6, qltPadded6, eq]

def positionLaneCheck : Bool :=
  opensP17.all fun o => (List.range o.t).all fun j =>
    let i := o.pd0+j/o.per
    decide (i < 3263) && outsideOpenings i

theorem positions_kept : positionLaneCheck = true := by decide +kernel

theorem posLane_same {o : Open6Q} (ho : o ∈ opensP17) {j : Nat} (hj : j < o.t) :
    ansLane6 physicalPlan (o.pd0+j/o.per) = ansLane6 P6 (o.pd0+j/o.per) := by
  have check := positions_kept
  unfold positionLaneCheck at check
  have eq := (List.all_eq_true.mp (List.all_eq_true.mp check o ho)) j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
  change ansLane6 physicalPlan _ = ansLane6 (planOf P17) _
  rw [physicalPlan_eq, planOf_P17_eq]
  exact (assn_unchanged (rawCount ▸ eq.1) eq.2).2

theorem posBits_same {ws : List RecursionFast.Word} {k : Nat} (hk : k < opensP17.length)
    {j : Nat} (hj : j < (opensP17.getD k default).t) (z : Nat) :
    ansBit6 physicalPlan ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z) =
    ansBit6 P6 ws ((opensP17.getD k default).pd0+j/(opensP17.getD k default).per)
      (j%(opensP17.getD k default).per*(opensP17.getD k default).h+z) := by
  have ho : opensP17.getD k default ∈ opensP17 := by
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  unfold ansBit6
  rw [posLane_same ho hj]

end Multiproof.SmallCaps

end ScopeSmallCapsQInputs

section ScopeLvm6XIndChain
-- lvm6 EXI: the descent's five levels chained against the opening's facts at `P18`. Per level, `levelX_back` with
-- the level's start tuple (final level: the final polynomial; mid level: `cand hi U` of the next level's tuple `U`,
-- whose `StartOK` comes from `TailFacts` as in `lvBack_of_open`); across levels, the machine's inputs (`LvRun`: the
-- front's words and challenges in the round tables, the glue's start columns) are tied to the opening's log by
-- `Mach` (the EXF/EXG facts, a hypothesis here). New.



/-!
# The five levels

* **`LvRun`**: a level's machine inputs after its transition (layout, `TblOK` for the rounds `rs`, the start
  columns representing `Tc`, `Inv`, no output). **`RepAt M L d U`**: the level's columns in `M` represent `U`.
* **`levelX_run`**: `levelX_back` from `LvRun`. **`h3_of_round`**: W1's `RoundOK` gives `d + 3 ≤ A` per round.
* **`fin_step`** / **`mid_step`**: one level of the ladder on the machine, from the opening's facts of that level.
* **`RunMid`**, **`RunFin`**: the log runs of a level's pieces (the witnesses `OpenSem` names); **`GlueIn`**,
  **`FinIn`**: the machine's inputs of a level for those witnesses; **`Mach`**: all five, for every decomposition
  of the opening's log (`lvRun`: the state after the first `j` levels of `descX6`).
* **`chainD`**: from `OpenSem` at `ladD` and `Mach`, the descent's level-0 columns represent a level-0 tuple of
  the list satisfying the claim (`Back`'s facts), with `Inv` and the front's output.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal

/-! ## A level from its machine inputs -/

/-- **A level's machine inputs** at state `s`: the level's numbers, the transition's `Inv` and output, the layout,
the round tables of the rounds `rs` on the level's word `Q`, the start columns representing `Tc`. -/
structure LvRun (I : Array Word) (i : ℕ) (L : LevelX) (s : St) (h d tb tS m J : ℕ) (nc : ℕ → ℕ) (nO lo : ℕ)
    (dom : Fin (2 ^ h) ↪ E2) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J)) (Tc : CT E2 m) : Prop where
  hh : ht6 i = h
  hN64 : ht6 i + 1 ≤ 64
  hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i
  hB : regs ≤ L.B
  hE : fdEnd L.B (ht6 i) < 2 ^ 64
  hd : d + 3 ≤ 2 ^ ht6 i
  hcol : fdEnd L.B (ht6 i) ≤ L.colB
  hstr : 2 ^ ht6 i ≤ L.str
  htb : regs ≤ tb
  htS : regs ≤ tS
  htr : Inv (semXIR I L.tr s).M
  hO : (semXIR I L.tr s).o = s.o
  hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) d tS r (colsL (semXIR I L.tr s).M (ht6 i + 1)
      (ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
    GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0
  hJ : (L.gs.map GroupX.nr).sum = J
  hnc : nO ≤ nc J
  hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q
  hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc
  hlo : lo ≤ L.B
  hfr : ∀ x, regs ≤ x → x < lo → rd (semXIR I L.tr s).M x = rd s.M x

/-- **The level's first `n` columns in `M` represent `U`** (`d + 1` coefficients a column). -/
def RepAt (M : Mem) (L : LevelX) (d n : ℕ) {m : ℕ} (U : Tup E2 m) : Prop :=
  ∃ Tc : CT E2 m, RepT d Tc U ∧ ColsRepN d n (fun q x ↦ rdK M (L.colB + L.str * q + x)) Tc

/-- **`levelX_back` from the machine inputs.** -/
theorem levelX_run (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} {nc : ℕ → ℕ} {nO lo : ℕ}
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j)) {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ h) (m + J)} {Tc : CT E2 m} (H : LvRun I i L s h d tb tS m J nc nO lo dom rs Q Tc)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s) {P : Tup E2 m}
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ T : Tup E2 (m + J), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ ∧
      RepAt (semXIR I (levelX i L) s).M L d nO T ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨T, Tc', h1, h2, h3', h4, h5, h6, h7, h8⟩ := levelX_back I i L s nc H.hh hdom H.hN64 H.hB H.hE H.hNN H.hd
    H.hcol H.hstr H.htb H.htS H.htr H.hlay H.hJ rs Q H.hT hG hch ha h3 H.hC hR hP hA hW
  exact ⟨T, h2, h3', h4, ⟨Tc', h1, h5.mono H.hnc⟩, h6, h7.trans H.hO, fun x hx hlo ↦
    (h8 x hx (lt_of_lt_of_le hlo H.hlo)).trans (H.hfr x hx hlo)⟩

/-- **A round's threshold exceeds `d + 2`** (W1's `RoundOK`: `n·d < (A − 1)²`, with `1 ≤ d`, `d + 3 ≤ n`). -/
theorem h3_of_round {n d A : ℕ} (h : n * d < (A - 1) * (A - 1)) (hd : 1 ≤ d) (hn : d + 3 ≤ n) : d + 3 ≤ A := by
  by_contra hc
  have h1 : A - 1 ≤ d + 1 := by omega
  have h2 : (A - 1) * (A - 1) ≤ (d + 1) * (d + 1) := Nat.mul_self_le_mul_self h1
  have h4 : (d + 1) * (d + 1) ≤ n * d := by nlinarith
  omega

section Steps

variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}

/-- **The final level on the machine**: from the level's opening facts (rounds, final polynomial `fpoly sc`) and
the machine's inputs with start columns representing `fpoly sc`. -/
theorem fin_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ nO lo : ℕ} (V : FinLv E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hok : FinOK I' εmax V a) (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (ptK j)) (hd1 : 1 ≤ V.Fv.d)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : V.WOK w) (rs : List (Rnd E2)) (sc : List E2)
    (hG : GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ)
    (hA : aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤
      (agree V.Fv.dom (V.Fv.fpoly sc) (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card)
    (hC : V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly sc) = foldsC ℓ rs σ)
    (hM : ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
      LvRun I i L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc) :
    ∃ U : Tup E2 (0 + ℓ), DegLE V.Fv.d U ∧ a ≤ (agree V.Fv.dom U (V.word (cs.take (V.i + 1)))).card ∧
      WI.den w U = σ ∧ RepAt (semXIR I (levelX i L) s).M L V.Fv.d nO U ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  have hC' := hC hw
  rw [den_wFolds] at hC'
  exact levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (V.Fv.fdeg sc) hA hC'

/-- **A mid level on the machine**: from the level's opening facts (rounds, `TailFacts` of the tail `o`), a tuple
`U` of the next level satisfying the next claim, and the machine's inputs with start columns representing
`cand o.hi U`. -/
theorem mid_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLv E2 WI (2 ^ h) ℓ n' ℓ') (rest : Lad E2 WI n' ℓ') {a : ℕ}
    (hok : MidOK I' εmax M a rest.i rest.dom rest.d rest.WOK) (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (ptK j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedC (foldsC ℓ rs σ) o.y o.lam o.c)
    (hM : ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
      LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ RepAt (semXIR I (levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb, hc⟩ := htf
  rw [hok.den_wGlue w hw rs o, hc] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hq0 := congrFun hq 0
  simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact sub_eq_zero.mp hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps

/-! ## The machine's inputs, tied to the opening's log -/

/-- **A mid level's runs** on the log `l`: the rounds return `rs`, the tail returns `o`, the rest is `l'`. -/
def RunMid {n ℓ n' ℓ' : ℕ} (M : MidLv E2 WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsP chalE2 M.g ℓ).after l₁ = some (.ret rs) ∧
    (tailP M.L chalE2 M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o)

/-- **The final level's runs** on the log `l`: the rounds return `rs`, the final scalars are `sc`. -/
def RunFin {n ℓ : ℕ} (V : FinLv E2 WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsP chalE2 V.g ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2 V.Fv.nf).after l₃ = some (.ret sc)

/-- **The heap below `b` is the front's**: `s` agrees with `s₀` on `[regs, b)`. -/
def Agree (s₀ s : St) (b : ℕ) : Prop := ∀ x, regs ≤ x → x < b → rd s.M x = rd s₀.M x

/-- **A mid level's machine inputs** at state `s` (after the next level `Lp`) for the rounds `rs` and the tail `o`:
for every tuple `U` the next level's first `nP` columns represent (degree `d'`), if the heap below `b` is still the
front's (`s₀`) and `Inv` holds, the level's transition (with the glue) starts from columns representing `cand o.hi U` and keeps the
heap below `lo`. -/
def GlueIn (I : Array Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St) {h ℓ n' ℓ' : ℕ}
    (M : MidLv E2 WtE (2 ^ h) ℓ n' ℓ') (d' nP nO : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs : List (Rnd E2)) (o : TailOut E2 M.L.ko M.L.t (2 ^ h)) : Prop :=
  ∀ U : Tup E2 (0 + ℓ'), RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M → ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
    LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

/-- **The final level's machine inputs** at state `s` for the rounds `rs` and the final scalars `sc`. -/
def FinIn (I : Array Word) (k : ℕ) (L : LevelX) (lo : ℕ) (s : St) {h ℓ : ℕ} (V : FinLv E2 WtE (2 ^ h) ℓ) (nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
    LvRun I k L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc

/-- **The state after the first `j` levels** of `descX6` (levels `3, …, 4 − j`). -/
def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (levelX (2 - j) (Lv (2 - j))) (lvRun I Lv s₀ j)

/-- **The descent's machine inputs at `P18`** (the front's words and challenges, the levels and their glue): for
every decomposition of the opening's log `l` into the levels' runs, each level's inputs at the state the levels below
leave, given that the heap below `b` is still the front's; levels 4–1 keep the heap below `b`, level 0 leaves `n₀`
columns. -/
def Mach (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    RunMid mid0 l rs0 o0 l1 → RunMid mid1 l1 rs1 o1 l2 → RunFin finD l2 rs2 sc →
    FinIn I 2 (Lv 2) b (lvRun I Lv s₀ 0) finD (2 * 2 ^ 5) cs rs2 sc ∧
    GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (lvRun I Lv s₀ 1) mid1 finD.Fv.d (2 * 2 ^ 5) (2 * 2 ^ 4) cs rs1 o1 ∧
    GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (lvRun I Lv s₀ 2) mid0 mid1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

theorem Agree.step {s₀ s s' : St} {b : ℕ} (h : Agree s₀ s b)
    (hf : ∀ x, regs ≤ x → x < b → rd s'.M x = rd s.M x) : Agree s₀ s' b :=
  fun x hx hb ↦ (hf x hx hb).trans (h x hx hb)

/-! ## The chain -/

/-- Chain the final level and two intermediate levels on the extractor's machine. -/
theorem chainD (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 22) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2 ladD (w₀ cl) cl.2 (532601 - 5) cs l) (hM : Mach I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 5), DegLE (2 ^ 17 - 1 + 5) U ∧
      532601 - 5 ≤ (agree (domE 21 (by norm_num)) U (wordE true 0 (0 + 5) 21 cs)).card ∧
      WtE.den (w₀ cl) U = cl.2 ∧ RepAt (lvRun I Lv s₀ 3).M (Lv 0) (2 ^ 17 - 1 + 5) n₀ U ∧
      Inv (lvRun I Lv s₀ 3).M ∧ (lvRun I Lv s₀ 3).o = s₀.o := by
  obtain ⟨k0, k1, k2⟩ := ladD_ok
  have hw0 : mid0.WOK (w₀ cl) := ⟨rfl, MA_w₀ cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, sc, c2, d2, f2, hsc, hA2, hC2⟩ := hs2
  obtain ⟨m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
    ⟨a2, c2, d2, by rw [e2, f2], hr2, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have g0 : Agree s₀ (lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := fin_step I 2 (Lv 2) (lvRun I Lv s₀ 0) finD k2 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ 8 - 1 + 5; norm_num) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have g1 : Agree s₀ (lvRun I Lv s₀ 1) b := g0.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := mid_step I 1 (Lv 1) (lvRun I Lv s₀ 1) mid1 _ k1 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ (12 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2 (m1 U2 hR2 g1 hI2)
  have g2 : Agree s₀ (lvRun I Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := mid_step I 0 (Lv 0) (lvRun I Lv s₀ 2) mid0 _ k0 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ (16 + 1) - 1 + 5; norm_num) (w₀ cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g2 hI1)
  have e : mid0.word (cs.take (mid0.i + 1)) = wordE true 0 (0 + 5) 21 cs := ladD_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans hO2)⟩

end Lvm6.X

end ScopeLvm6XIndChain

section ScopeLvm6XLv18
-- lvm6 EXG (DP6 §2 item 3): the concrete descent (at `P17` heights since PORT17 X1). Per level a layout (buffers, tables, scratch, columns)
-- in the `2^31` words, the groups (level 0: six one-round groups of 4, 8, 16, 32, 64, 67 columns; levels 1–4: one
-- group of four rounds × 32 columns), the transitions with the level glue (`tr0M`, `trM`, `trF`) and `finX`
-- (`finIR`, the 34 stack slots from level 0's real columns). Proved: `GroupOk` of every group, `LevelOk` at levels
-- 1–4, `LevelSz`, `sizeIR ≤ 2^19`, **`DescOk6`** (directly: level 0's 191 columns exceed `lns 0 = 130`, so `LevelOk 0`
-- fails — `not_levelOk_0` — but the whole descent is within `descCost6 + 2^43`), the layout facts `levelX_cols`
-- and `glueIR_cols` need, and `GrpsOK` from X9's tables and the agreement fact (`grpsOK`). New.



/-!
# The descent (at `P17`: heights `ht6 = 20 … 16`, `kapD = 18, 14, 10, 6, 2`)

* `kapD i`, `rndD i`, `dD i = 2^κ − 1 + ℓ`: W1's `ladD` levels at `P17` (PORT17, X1): `(κ, ℓ) = (18,6), (14,4), (10,4), (6,4), (2,4)`.
* Layout: `bfD i k` (buffer `k`, `bsz` words; levels 1–4 buffer `0` is the committed rows `wB6 i`), `tbD`, `tSD`,
  `BD`, `colBD`, `strD i = 2^ht6 i`. At `P18` level 0 (last in time) used `[2^28, 2^31)` and
  `[wB6 0 + 46·2^21, 2^28)`, levels 1–4 `[331350016, 470696192 + 32·2^17)`; at `P17` the bases are kept and every
  table and column block halves with its height.
* `gsD`, `ncD` (columns at round `r`: `2·2^r`; level 0 ends with 67 = lanes `0 … 33` real and imaginary, enough
  for the 34 stack slots), `FrontA` (the cells the front fills: challenge pairs, high parts, final scalars), `LvD`,
  `finX`.
* **`groupOk`**, **`levelOk`** (`1 ≤ i < 3`), **`not_levelOk_0`**, **`levelSz`**, **`sizeIR_desc`**,
  **`descOk6`**, **`grpsOK`**, `layoutD`, `glueLay`; `rep_start_0 … _4`: the starts are W1's
  `mid0 … mid3` candidates and `finD`'s final polynomial (`rep_cand`, `rep_fpoly`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-! ## Parameters -/

/-- Level `i`'s message variables (W1's `ladD`). -/
def kapD : ℕ → ℕ
  | 0 => 17
  | 1 => 13
  | 2 => 8
  | 3 => 6
  | _ => 2

/-- Level `i`'s fold rounds. -/
def rndD : ℕ → ℕ
  | 0 => 5
  | 2 => 5
  | _ => 4

/-- Level `i`'s degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-! ## The layout -/

/-- Buffer `k` of level `i` (`bsz (ht6 i) 0 (rndD i) k` words). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [536870912, 1073741824, 1342177280, 1476395008, 469762048, 503316480].getD k 0
  | 1, k => [268435456, 331350016, 348127232, 356515840, 360710144].getD k 0
  | 2, k => [301989888, 407900224, 416288832, 420483136, 422580288, 423628864].getD k 0
  | 3, k => [318767104, 446177408, 450371712, 452468864, 453517440].getD k 0
  | _, k => [327155712, 465318080, 467415232, 468463808, 468988096].getD k 0

/-- The loaders' table. -/
def tbD : ℕ → ℕ
  | 0 => 528482304
  | 1 => 362807296
  | 2 => 424153152
  | 3 => 454041728
  | _ => 469250240

/-- The builder's table. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch. -/
def BD : ℕ → ℕ
  | 0 => 1543503872
  | 1 => 362807360
  | 2 => 424153216
  | 3 => 454041792
  | _ => 469250304

/-- The columns. -/
def colBD : ℕ → ℕ
  | 0 => 1610612736
  | 1 => 374345792
  | 2 => 429400192
  | 3 => 456929472
  | _ => 470696192

/-- The column stride. -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-! ## The groups -/

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups. -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 1 4 2, grpD 0 1 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32]
  | 2 => [grpD 2 5 64 32]
  | i => [grpD i 4 32 16]

/-- The columns at round `r` of level `i`. -/
def ncD (_ r : ℕ) : ℕ := 2 * 2 ^ r

/-- **The cells the front fills**: the challenge pairs `ch i k` (W1's `(α, β)` of round `k` of level `i`, two `E2`),
the high parts `hi i` (`E2` scalar `k` at `hi i + 2k`), the final scalars `s`. -/
structure FrontA where
  ch : ℕ → ℕ → ℕ
  hi : ℕ → ℕ
  s : ℕ

/-- **The levels** (`P17`): level 0 glues level 1's columns and expands the committed rows; levels 1–3 glue the
next level's columns; level 4 starts from `s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 2 => ⟨trF (kapD 2) 5 F.s (colBD 2) (strD 2) (ht6 2) (bfD 2) (F.ch 2) (tbD 2) (tSD 2), gsD 2, BD 2,
      colBD 2, strD 2⟩
  | i => ⟨trM (kapD (i + 1)) (rndD (i + 1)) 4 (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i) (strD i) (ht6 i) (bfD i)
      (F.ch i) (tbD i) (tSD i), gsD i, BD i, colBD i, strD i⟩

/-- **The level-0 map**: stack half-slot `m` from level 0's column `2m` (lane `m`, real part). -/
def finX : XIR := finIR (fun m ↦ colBD 0 + strD 0 * (2 * m)) 32

/-! ## Groups and levels within budget -/

theorem dD_le {i : ℕ} (hi : i < 3) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

theorem sbPart {i : ℕ} (hi : i < 3) (B colB str tS K n : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) :
    LoopPart (sbIR (ht6 i + 1) (ht6 i) B colB str (dD i) tS K) (sbCap i n) where
  wf := wf_sbIR ..
  noLoopT := noLoopT_sbIR ..
  outs t := outs_sbIR _ _ _ _ _ _ _ _ t
  cost t := by
    have hd := dD_le hi
    have h21 := ht6_le i
    have hp : 2 ^ ht6 i ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) h21
    have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [cost_sbIR _ _ _ _ _ _ _ _ t (by omega) (lt_of_le_of_lt hp (by norm_num)) (by omega) hK64]
    have h1 := sbCost_le (K := K) h21 (show dD i + 1 ≤ 2 ^ ht6 i by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (ht6 i + 13)) hK
    simp only [sbCap]
    omega
  low := allBelow_sbIR ..

theorem grpOk {i : ℕ} (hi : i < 3) (nr n K : ℕ) (hK : K ≤ n) (hK64 : K < 2 ^ 64) (hn : n ≤ lns i) :
    GroupOk i (grpD i nr n K) :=
  ⟨sbPart hi _ _ _ _ K n hK hK64, ⟨ldF_part _ _ (ht6_le i), allBelow_ldF ..⟩, dD_le hi, hn⟩

theorem groupOk {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, GroupOk i g := by
  intro g hg
  interval_cases i <;> simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
  · rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by simp [lns])
  · subst hg
    exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by decide)
  · subst hg
    exact grpOk (by decide) _ _ _ (by norm_num) (by norm_num) (by decide)

theorem trPart (F : FrontA) {i : ℕ} (hi : i < 3) : PartOk (LvD F i).tr trCap := by
  interval_cases i
  · exact tr0M_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)
  · exact trM_part _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · exact trF_part _ _ _ _ _ _ _ _ _ _ (by decide) (by norm_num) (by decide)

/-- **`LevelOk` at levels 1–4.** -/
theorem levelOk (F : FrontA) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) : LevelOk i (LvD F i) := by
  refine ⟨trPart F hi, ?_, ?_, ?_, ?_⟩
  · have := groupOk hi
    interval_cases i <;> exact this
  all_goals interval_cases i <;> simp [LvD, gsD, grpD, rds, lns]

/-- Level 0's columns: `4 + 8 + 16 + 32 + 64 = 124`. -/
theorem lanesD_0 (F : FrontA) : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 124 := by
  simp [LvD, gsD, grpD]

/-! ## Sizes -/

theorem sizeIR_finIR (src : ℕ → ℕ) : ∀ k, sizeIR (finIR src k) = 1 + 31 * k
  | 0 => rfl
  | k + 1 => by
    simp only [finIR, sizeIR, sizeIR_finIR src k]
    rw [show sizeIR (mcpIR stride6 (src k) 1 (colB6 + k * stride6)) = 30 from rfl]
    ring

theorem levelSz (F : FrontA) {i : ℕ} (hi : i < 3) : LevelSz i (LvD F i) := by
  have hsb : ∀ g ∈ gsD i, sizeIR g.sb ≤ sbSz := by
    intro g hg
    have e1 : sizeIR (wtabNIR (ht6 i + 1) (tbA' (BD i) (ht6 i))) ≤ 8000 := by
      interval_cases i <;> decide +kernel
    have e2 : sizeIR (fwdNIR (ht6 i + 1) (ht6 i) (tbA' (BD i) (ht6 i))) ≤ 7000 := by
      interval_cases i <;> decide +kernel
    have key : ∀ K, sizeIR (sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K) ≤ sbSz :=
      fun K ↦ by
        have := sizeIR_sbIR_le (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K
        simp only [sbSz]; omega
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key _
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key _
  have hld : ∀ g ∈ gsD i, sizeIR g.ld ≤ ldSz := by
    intro g hg
    have key : sizeIR (ldF (tbD i) (BD i) (ht6 i)) ≤ ldSz := by rw [sizeIR_ldF]; simp only [ldSz]; norm_num
    interval_cases i
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key
    · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; exact key
  interval_cases i
  · exact ⟨sizeIR_tr0M_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trM_le _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), hsb, hld, by simp [LvD, gsD, gCap]⟩
  · exact ⟨sizeIR_trF_le _ _ _ _ _ _ _ _ _ _ (by norm_num), hsb, hld, by simp [LvD, gsD, gCap]⟩

/-- **The descent fits `2^19` statements** (`P17`). -/
theorem sizeIR_desc (F : FrontA) : sizeIR (descX6 (LvD F) finX) ≤ 2 ^ 19 :=
  sizeIR_descX6_le (fun i hi ↦ levelSz F hi) (by rw [finX, sizeIR_finIR]; simp only [finSz]; norm_num)

theorem sizeIR_desc_tight (F : FrontA) : sizeIR (descX6 (LvD F) finX) ≤ 340000 := by
  have h0 := sizeIR_levelX_le (levelSz F (i := 0) (by norm_num))
  have h1 := sizeIR_levelX_le (levelSz F (i := 1) (by norm_num))
  have h2 := sizeIR_levelX_le (levelSz F (i := 2) (by norm_num))
  simp only [gCap, trSz] at h0 h1 h2
  have hf : sizeIR finX ≤ 2 ^ 13 := by rw [finX, sizeIR_finIR]; norm_num
  rw [descX6, sizeIR_seq, sizeIR_seq, sizeIR_seq]
  omega

/-! ## `DescOk6` -/

theorem levelX_struct' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs hg
  exact ⟨⟨htr.wf, by simp +decide [WF], a⟩, ⟨htr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, htr.outs, c, Nat.add_zero]⟩

/-- A level's cost from its actual rounds and columns (no `LevelOk` needed). -/
theorem cost_levelX_le' {i : ℕ} {L : LevelX} (htr : PartOk L.tr trCap) (hg : ∀ g ∈ L.gs, GroupOk i g)
    (hnr : ∀ g ∈ L.gs, g.nr ≤ rds i) (t : ℕ) :
    cost (levelX i L) t ≤ trCap + 4 +
      (L.gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 27 + 23) +
        (L.gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 11 * L.gs.length := by
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg' ↦ ⟨hg g hg', hnr g hg'⟩
  have h4 := htr.cost t
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  omega

/-- A level's bound at its actual rounds `R`, columns `Ln` and groups `G` (`cost_levelX_le'`). -/
def lvB (i R Ln G : ℕ) : ℕ :=
  trCap + 4 + R * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 27 + 23) +
    Ln * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 11 * G

/-- The numbers: five levels at their actual rounds and columns, and `fin`, within `descCost6 + 2^43`. -/
theorem budgetD :
    lvB 0 5 124 5 + lvB 1 4 128 1 + lvB 2 5 320 1 + finCap + 3 ≤
      descCost6 + 2 ^ 43 := by
  simp only [lvB, descCost6, descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC,
    trCap, ldCap, finCap]
  norm_num

theorem nrD {i : ℕ} (hi : i < 3) : ∀ g ∈ gsD i, g.nr ≤ rds i := by
  intro g hg
  interval_cases i
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; simp [grpD, rds]
  · simp only [gsD, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; simp [grpD, rds]

theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t +
      (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1 := rfl

/-- **`DescOk6` of the descent** (`P17`). -/
theorem descOk6 (F : FrontA) : DescOk6 (descX6 (LvD F) finX) := by
  have hg : ∀ i < 3, ∀ g ∈ (LvD F i).gs, GroupOk i g := fun i hi ↦ by
    have := groupOk hi; interval_cases i <;> exact this
  have hn : ∀ i < 3, ∀ g ∈ (LvD F i).gs, g.nr ≤ rds i := fun i hi ↦ by
    have := nrD hi; interval_cases i <;> exact this
  obtain ⟨w2, n2, o2⟩ := levelX_struct' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := levelX_struct' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := levelX_struct' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num))
  have hf := finIR_part32 (fun m ↦ colBD 0 + strD 0 * (2 * m))
  refine ⟨⟨w2, w1, w0, hf.wf⟩, ⟨n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · have of : outs finX t = 0 := hf.outs t
    simp only [descX6, outs, o2, o1, o0, of]
  · have c0 : cost (levelX 0 (LvD F 0)) t ≤ lvB 0 5 124 5 := by
      have h := cost_levelX_le' (trPart F (i := 0) (by norm_num)) (hg 0 (by norm_num)) (hn 0 (by norm_num)) t
      have e1 : ((LvD F 0).gs.map GroupX.nr).sum = 5 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 0).gs.map fun g ↦ g.nr * g.n).sum = 124 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 0).gs.length = 5 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c1 : cost (levelX 1 (LvD F 1)) t ≤ lvB 1 4 128 1 := by
      have h := cost_levelX_le' (trPart F (i := 1) (by norm_num)) (hg 1 (by norm_num)) (hn 1 (by norm_num)) t
      have e1 : ((LvD F 1).gs.map GroupX.nr).sum = 4 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 1).gs.map fun g ↦ g.nr * g.n).sum = 128 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 1).gs.length = 1 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have c2 : cost (levelX 2 (LvD F 2)) t ≤ lvB 2 5 320 1 := by
      have h := cost_levelX_le' (trPart F (i := 2) (by norm_num)) (hg 2 (by norm_num)) (hn 2 (by norm_num)) t
      have e1 : ((LvD F 2).gs.map GroupX.nr).sum = 5 := by simp [LvD, gsD, grpD]
      have e2 : ((LvD F 2).gs.map fun g ↦ g.nr * g.n).sum = 320 := by simp [LvD, gsD, grpD]
      have e3 : (LvD F 2).gs.length = 1 := by simp [LvD, gsD]
      rw [e1, e2, e3] at h
      exact h
    have cf : cost finX t ≤ finCap := hf.cost t
    have hb := budgetD
    rw [cost_descX6]
    omega

/-! ## Layout facts -/

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level. -/
theorem layoutD {i : ℕ} (hi : i < 3) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 64 ≤ 2 ^ 31 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–3 (from level `i + 1`'s columns): `κ_i = 4 + κ_{i+1}`, the start
columns' two rows hold `2^κ + ℓ` coefficients, the regions are disjoint and inside `2^31`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 2 ^ 31 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-! ## `GrpsOK` from X9's tables -/

/-- **A group's `GrpOK`** from the round tables (`TabW`) and per-round numeric layout facts. -/
theorem grpOK_of {M₀ : Mem} {N ℓ B colB str d tb tS J : ℕ} {bf : ℕ → ℕ} {C₀ : ℕ → ℕ → BF64} {nc : ℕ → ℕ}
    {sz : ℕ} {g : GroupX} {r K : ℕ} (hT : TabW M₀ J 0 tb tS bf J) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ : J < 63)
    (hsb : g.sb = sbIR N ℓ B colB str d tS K) (hld : g.ld = ldF tb B ℓ) (hm : g.m = d + 3) (hK : K < 2 ^ 64)
    (h64 : colB + str * g.n < 2 ^ 64) (hsz : colB + str * g.n ≤ sz) (hr : r + g.nr ≤ J)
    (hR : ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ 2 * 2 ^ (r + j) ≤ K ∧
      2 * 2 ^ (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧ 2 * 2 ^ (1 + (r + j)) ≤ 4096 ∧
      regs ≤ bf (J - (r + j)) ∧ bf (J - (r + j)) + 2 * 2 ^ (r + j) * 2 ^ ℓ ≤ B ∧
      regs ≤ bf (J - 1 - (r + j)) ∧ bf (J - 1 - (r + j)) + g.n + 2 * 2 ^ (1 + (r + j)) * (2 ^ ℓ - 1) ≤ B)
    (hL : ∀ j < g.nr, (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  refine ⟨K, hsb, hld, hm, hK, h64, hsz, by omega, fun j hj ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := TabW.entries hT hbf (by omega) (r := r + j) (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hR j hj
  rw [a1, a2, a3, a4]
  simp only [Nat.zero_add]
  refine ⟨b1, b2, b3, b4, b5, b6, b7, fun q hq p hp ↦ ?_, fun q hq ↦ ⟨by omega, fun p hp ↦ ?_⟩, hL j hj⟩
  · have := Nat.mul_le_mul_left (2 * 2 ^ (r + j)) (show p + 1 ≤ 2 ^ ℓ by omega)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left (2 * 2 ^ (1 + (r + j))) (show p ≤ 2 ^ ℓ - 1 by omega)
    omega

/-- **`GrpsOK` at every level** from X9's round tables (`TabW`, as `trIR_sem` leaves them), a heap of at least
`2^31` words, and the agreement fact (each round's list has `d + 3` positions). -/
theorem grpsOK {i : ℕ} (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 31 ≤ sz)
    (hT : TabW M₀ (rndD i) 0 (tbD i) (tSD i) (bfD i) (rndD i))
    (hL : ∀ r < rndD i, (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ r)).length = dD i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tbD i) (tSD i) C₀ (ncD i) sz
      (gsD i) 0 := by
  have hbf : ∀ k ≤ rndD i, bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndD i → (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ (r + j))).length = dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel
  all_goals
    simp only [gsD, GrpsOK]
    refine ⟨grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)), trivial⟩
    simp only [grpD] at hj
    interval_cases j <;> decide +kernel

/-! ## The starts are W1's -/

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- **Level 0 starts from W1's candidate**: `candC (kapD 0)` holds `mid0`'s `cand hi U` for level 1's decoded `U`. -/
theorem rep_start_0 {Tc : CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : RepT (2 ^ 13 - 1 + 4) Tc U)
    (hi : List E2) : RepT (dD 0) (candC (kapD 0) Tc hi) (Lvm6.Whir.mid0.L.cand hi U) :=
  rep_cand (ko := 16) (ℓ := 5) (h := 21) (κ' := 13) (ℓ' := 4) (h' := 19) (kq := 9) (t := 56) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 1 starts from `mid1`'s candidate. -/
theorem rep_start_1 {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 8 - 1 + 5) Tc U)
    (hi : List E2) : RepT (dD 1) (candC (kapD 1) Tc hi) (Lvm6.Whir.mid1.L.cand hi U) :=
  rep_cand (ko := 12) (ℓ := 4) (h := 19) (κ' := 8) (ℓ' := 5) (h' := 17) (kq := 6) (t := 38) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

/-- Level 2 starts from the terminal coefficients. -/
theorem rep_start_2 (s : List E2) : RepT (dD 2) (fun _ x ↦ s.getD x 0) (Lvm6.Whir.finD.Fv.fpoly s) :=
  rep_fpoly (κ := 8) (ℓ := 5) (by norm_num) (by norm_num) s

end W1

end Lvm6.X

end ScopeLvm6XLv18

section ScopeLvm6GspAsm
-- New for lvm6 (GSP, guard speed): NODE5b's `asmB6` with `Q.cells .K` from the prefix sums and the blocks' `tw .K` in one pass each
-- (`Lvm6GspRows`): `asmB6` computed `Q.cells .K` twice and `readdChk6F` mapped every block through `Block.tw`
-- (about 190 ms a pass over the deployed program's rows). No statement changes.



/-!
# `asmB6H` (`asmB6`, the Bool of `asmChk6`)

* `allRk`, `anyRk` (**`allRk_eq`**, **`anyRk_eq`**: the walk with the running rank is the indexed `all`/`any` at
  `Block.rank`); `linOkK`, `aliasInstK`, `rdReaddK` (**`rdReaddK_eq`**), `rdRowK`,
  `readdChkK` (**`readdChkK_eq : readdChkK = readdChkP`**).
* **`asmB6H_eq : asmB6H Ti = (asmChk6 Ti).b`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Loop Lvm.Typed Lvm6.Node Lvm6.Node.Asm
open Lvm6.Ty (TInst6)

/-! ## The template walk with the running rank -/

/-- `f` at every row and its rank among the `K` writers (from `k`), the rank counted along the walk. -/
def allRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => true
  | r :: rs, k => f r k && allRk f rs (k + wF .K r)

theorem rank_succ {B : Block} {n : ℕ} {r : Row} {rs : List Row} (h : B.tpl.drop n = r :: rs) :
    B.rank .K (n + 1) = B.rank .K n + r.w .K := by
  have hr : B.tpl[n]? = some r := by rw [← List.head?_drop, h, List.head?_cons]
  rw [Block.rank, Block.rank, List.take_add_one, hr, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

theorem allRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    allRk f rs (B.rank .K n) = (rs.zipIdx n).all fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [allRk, List.zipIdx_cons, List.all_cons, wF_eq, ← rank_succ h, allRk_drop f B rs (n + 1) h']

/-- **The walk is the indexed `all` at `Block.rank`.** -/
theorem allRk_eq (f : Row → ℕ → Bool) (B : Block) :
    allRk f B.tpl 0 = B.tpl.zipIdx.all fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := allRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h

/-- `f` at some row and its rank among the `K` writers (from `k`), the rank counted along the walk. -/
def anyRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => false
  | r :: rs, k => f r k || anyRk f rs (k + wF .K r)

theorem anyRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    anyRk f rs (B.rank .K n) = (rs.zipIdx n).any fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [anyRk, List.zipIdx_cons, List.any_cons, wF_eq, ← rank_succ h, anyRk_drop f B rs (n + 1) h']

theorem anyRk_eq (f : Row → ℕ → Bool) (B : Block) :
    anyRk f B.tpl 0 = B.tpl.zipIdx.any fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := anyRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h

/-- `linOkP`'s test of one row at its rank `rk` (`j` the loop index of `jf`). -/
def linRowK (cs : ℕ → Option Lvm.FK) (st tw jf a e : ℕ) (j : List ℕ) (r : Row) (rk : ℕ) : Bool :=
  match r.op, r.args with
  | .lin k k', [α₀, α₁] =>
    r.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
      st + tw * jf + rk == a &&
      [1, 2, 3, 4].any fun l ↦ decide (l ≤ e) && k == Lvm.Loop.Build.gpow l + 1 &&
        cs (α₀.at j) == some (Lvm.Loop.Build.gpow (e - l))
  | _, _ => false

/-- `linOkP`, the template walked with its running rank. -/
def linOkK (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) : Bool :=
  anyRk (linRowK cs st tw jf a e (unflat B.dims jf)) B.tpl 0

theorem linOkK_eq (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) :
    linOkK cs B st tw jf a e = linOkP cs B st tw jf a e := by
  simp only [linOkK, linOkP, anyRk_eq]
  rfl

/-- `o == some (g^e)`, the power only when `o` is a value. -/
def eqGpow (o : Option Lvm.FK) (e : ℕ) : Bool :=
  match o with
  | some v => v == Lvm.Loop.Build.gpow e
  | none => false

theorem eqGpow_eq (o : Option Lvm.FK) (e : ℕ) : eqGpow o e = (o == some (Lvm.Loop.Build.gpow e)) := by
  cases o <;> simp [eqGpow]

/-- `aliasInstP` with `linOkK` and `eqGpow`. -/
def aliasInstK (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (Bq : Block) (st twq jf a c e : ℕ) : Bool :=
  decide (e < cK) && (cs e).isNone && (cs c).isNone && wk c == wk e &&
    (eqGpow (cs a) e || linOkK cs Bq st twq jf a e)

/-- `rdReaddP` with `aliasInstK`. -/
def rdReaddK (_Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block) (st tw twq rk : ℕ)
    (r : Row) (src : CSrc) : Bool :=
  r.ty == .K && (r.args.getD 0 default).ty == .K &&
    match src with
    | .alias tgt => decide (tgt.length = B.size) && tgt.zipIdx.all fun x ↦
        aliasInstK cs wk cK Bq st twq x.2 ((r.args.getD 0 default).at (unflat B.dims x.2)) (st + tw * x.2 + rk) x.1
    | _ => false

theorem rdReaddK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block)
    (st tw twq rk : ℕ) (r : Row) (src : CSrc) :
    rdReaddK Ti cs wk cK B Bq st tw twq rk r src = rdReaddP Ti cs wk cK B Bq st tw twq rk r src := by
  simp only [rdReaddK, rdReaddP, aliasInstK, aliasInstP, linOkK_eq, eqGpow_eq]
  rfl

/-- `rdRowP` at the row's rank `k`. -/
def rdRowK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B : Block) (b : ℕ) (Bq : Block)
    (st tw twq : ℕ) (r : Row) (k : ℕ) : Bool :=
  match r.op with
  | .readd _ _ => rdReaddK Ti cs wk cK B Bq st tw twq k r ((Ti.lay.blocks.getD b default).srcK.getD k default)
  | _ => true

/-- `readdChkP`, each template walked with its running rank. -/
def readdChkK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) : Bool :=
  Ti.Q.blocks.zipIdx.all fun bx ↦
    allRk (rdRowK Ti cs wk cK bx.1 bx.2 (Ti.Q.blk bx.2) (stf bx.2) (twf bx.2) (twf bx.2)) bx.1.tpl 0

theorem readdChkK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) :
    readdChkK Ti cs wk cK stf twf = readdChkP Ti cs wk cK stf twf := by
  simp only [readdChkK, readdChkP, rdBlkP, allRk_eq, rdRowK, rdReaddK_eq]
  rfl

/-! ## `asmB6` -/

/-- **`asmB6`**: the cell count once, the blocks' `tw .K` by `twF`, the templates walked with the rank. -/
def asmB6H (Ti : TInst6) : Bool :=
  let tws := Ti.Q.blocks.map (twF .K)
  let ps := stPsW Ti.Q tws
  let twA := tws.toArray
  let cK := ps.getD Ti.Q.blocks.length 0
  decide (cK < 2 ^ 64 - 1) && decide (Dep.sbC + 2 ^ 16 ≤ cK) &&
    readdChkK Ti (cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray))) (wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)
      cK (stOf Ti.Q ps) (fun b ↦ twA.getD b 0)

theorem asmB6H_eq (Ti : TInst6) : asmB6H Ti = (asmChk6 Ti).b := by
  have hc : (stPsW Ti.Q (Ti.Q.blocks.map (·.tw .K))).getD Ti.Q.blocks.length 0 = Ti.Q.cells .K := cells_stOf Ti.Q
  simp only [asmB6H, asmChk6, Lvm6.Node.Chk.ofBool, asmB6, twF_fun, hc, readdChk6F, readdChk6F.readdGo,
    readdChk6F.readdGo2, readdChkK_eq]

end Lvm6.Gsp

end ScopeLvm6GspAsm

section ScopeLvm6NodeGuardC
-- New for lvm6 (WP GRD, RV4 M1 and M3). Run-time Bools for the program facts the wiring bridge takes (`wf`,
-- `twinsOk`, `NoE3`) and for the stream and signature cells' words, each with its soundness lemma; and the `σ_leaf`
-- copy rows (`sigLeafCopy6_spec`) on the deployed circuit. For `staticOk6` (NODE3 phase 3 adds them).



/-!
# Program and cell facts as guard Bools (WP GRD)

Each Bool runs once per verifier process in one pass over the templates or cells (no instance or entry
enumeration); each comes as `xB` + `xB_sound` to a named Prop (PFW: `Chk.ofBool` at PF-0, a field at PF-1).
* **`wfB`** (`Q.wf = true`): `Program.wf` recomputes `Q.start`, `Block.rank` and `Block.tw` per row (quadratic in a
  glue block's template). `wfB` walks the blocks with the running pointer (season 1's `BlocksOk`,
  `wf_of_blocksOk`) and each template with the running rank; `tw` once per block.
* **`twinsOkB`** (`Q.twinsOk`, already one pass). **`noE3B`** (`NoE3 Q lay`): every cell an entry reads is a `K`
  cell, every auxiliary weight is in `K`.
* **`streamCellsB`**, **`sigCellsB`** (RV4 M3; premise `lay.okB Q`, the guard's first check) over the parameters
  `CellPar`: **`StreamCells`**, **`SigCells`** (`CellsAt`: no constant, word `base + j`; words through `FL`).
* **`GrdFacts Ti c`**: the five as named fields (`wf`, `twinsOk`, `noE3`, `streamCells`, `sigCells`);
  **`grdB`/`grdB_sound`** checks all five on one `FL`. `cellPar6`, `cells6`: the deployed instance.
  **`memTi_cell`**: such a cell's value is its word's.
* **`sigLeaf_of_tgoodE`**: `σ_leaf` as the leaf walk reads it (`sigIl.sg = dstC`) is `σ_leaf` as stored
  (`sgC + 597`), from `famQ6`'s copy rows (`sigLeafCopy6_spec`) and the flag.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.QSig Lvm.E2V LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3)

/-! ## `wf` in one pass -/

/-- `Block.tw` from its two values. -/
def twOf (tK tE : ℕ) : Ty → ℕ
  | .K => tK
  | .E => tE

theorem twOf_tw (B : Block) : twOf (B.tw .K) (B.tw .E) = B.tw := by
  funext τ
  cases τ <;> rfl

/-- The template walk of a block at `p`: row `r` at the running rank `c`. -/
def tplOkL (p : Ptr) (dims : List ℕ) (tK tE : ℕ) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC (fun τ ↦ p.at τ + c.at τ) dims (twOf tK tE) r && tplOkL p dims tK tE (c.adv [.row r]) rs

/-- The block walk: every block at its pointer. -/
def blocksOkL : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs => tplOkL p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl && blocksOkL (p.advBs [B]) bs

/-- **`Program.wf` in one pass.** -/
def wfB (Q : Program) : Bool := blocksOkL ⟨Q.nInK, Q.nInE⟩ Q.blocks

theorem tplOkL_sound (p : Ptr) (dims : List ℕ) (tK tE : ℕ) : ∀ (c : Ptr) (rs : List Row),
    tplOkL p dims tK tE c rs = true → ∀ t < rs.length,
      rowOkC (fun τ ↦ p.at τ + (c.at τ + ((rs.take t).map (Row.w τ)).sum)) dims (twOf tK tE)
        (rs.getD t default) = true
  | _, [], _, t, ht => absurd ht (Nat.not_lt_zero t)
  | c, r :: rs, h, t, ht => by
    simp only [tplOkL, Bool.and_eq_true] at h
    cases t with
    | zero =>
      have e : (fun τ ↦ p.at τ + (c.at τ + (((r :: rs).take 0).map (Row.w τ)).sum)) = fun τ ↦ p.at τ + c.at τ := by
        funext τ
        simp
      rw [e]
      exact h.1
    | succ t =>
      have ih := tplOkL_sound p dims tK tE (c.adv [.row r]) rs h.2 t (by simpa using ht)
      have e : (fun τ ↦ p.at τ + (c.at τ + (((r :: rs).take (t + 1)).map (Row.w τ)).sum)) =
          fun τ ↦ p.at τ + ((c.adv [.row r]).at τ + ((rs.take t).map (Row.w τ)).sum) := by
        funext τ
        cases τ <;> simp [Ptr.at, Ptr.adv, segsW_eq_sum, Seg.w] <;> omega
      rw [e, List.getD_cons_succ]
      exact ih

theorem blockOkAt_of_tplOkL {p : Ptr} {B : Block} (h : tplOkL p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl = true) :
    blockOkAt p B = true := by
  simp only [blockOkAt, List.all_eq_true, List.mem_range]
  intro t ht
  have := tplOkL_sound p B.dims _ _ _ _ h t ht
  rw [twOf_tw] at this
  have e : (fun τ ↦ p.at τ + B.rank τ t) =
      fun τ ↦ p.at τ + ((⟨0, 0⟩ : Ptr).at τ + ((B.tpl.take t).map (Row.w τ)).sum) := by
    funext τ
    cases τ <;> simp [Ptr.at, Block.rank]
  rw [e]
  exact this

theorem blocksOkL_sound : ∀ (p : Ptr) (bs : List Block), blocksOkL p bs = true → BlocksOk p bs
  | _, [], _ => trivial
  | p, B :: bs, h => by
    simp only [blocksOkL, Bool.and_eq_true] at h
    exact ⟨blockOkAt_of_tplOkL h.1, blocksOkL_sound _ bs h.2⟩

theorem wfB_sound {Q : Program} (h : wfB Q = true) : Q.wf = true :=
  wf_of_blocksOk Q (blocksOkL_sound _ _ h)

/-! ## `NoE3` from the templates and the auxiliary rows -/

/-- Operands `0 … n-1` of `r` are `K` cells. -/
def argsKB (r : Row) (n : ℕ) : Bool := (List.range n).all fun k ↦ (r.args.getD k default).ty == .K

/-- Every cell an entry of `r` reads (`instEntsX`) is a `K` cell. -/
def rowNoE3B (r : Row) : Bool :=
  match r.op with
  | .muladd => argsKB r 3 && r.ty == .K
  | .lin _ _ => argsKB r 2 && r.ty == .K
  | .assert0 => argsKB r 2
  | .fixmul => argsKB r 2 && r.ty == .K
  | .e2 .mul false => argsKB r 6 && r.ty == .K
  | .e2 (.lin _ _ _) false => argsKB r 4 && r.ty == .K
  | _ => true

/-- A coefficient in `K`. -/
def isKB (w : FE) : Bool := decide (w.c₁ = 0) && decide (w.c₂ = 0)

/-- An auxiliary operand reads no `E` cell. -/
def aopNoE3B : AOp → Bool
  | .cell a => a.ty == .K
  | _ => true

/-- **`NoE3` at run time**: the templates' rows, the auxiliary rows' weights and cells. -/
def noE3B (Q : Program) (lay : Lay) : Bool :=
  Q.blocks.all (fun B ↦ B.tpl.all rowNoE3B) &&
    lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1

/-- Weighted words with coefficients in `K`. -/
def KL (l : List (ℕ × FE)) : Prop := ∀ q ∈ l, q.2.c₁ = 0 ∧ q.2.c₂ = 0

/-- Entries with coefficients in `K`. -/
def KE (l : List Ent) : Prop := ∀ e ∈ l, e.c.c₁ = 0 ∧ e.c.c₂ = 0

theorem kl_append {l l' : List (ℕ × FE)} (h : KL l) (h' : KL l') : KL (l ++ l') := fun q hq ↦
  (List.mem_append.mp hq).elim (h q) (h' q)

theorem kl_single (y : ℕ) (c : FK) : KL [(y, FE.ofK c)] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact ⟨rfl, rfl⟩

theorem ke_append {l l' : List Ent} (h : KE l) (h' : KE l') : KE (l ++ l') := fun e he ↦
  (List.mem_append.mp he).elim (h e) (h' e)

theorem ke_tagE {o x : ℕ} {l : List (ℕ × FE)} (h : KL l) : KE (tagE o x l) := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact h q hq

theorem isK_ofK_c0 {w : FE} (hw : w.c₁ = 0 ∧ w.c₂ = 0) : w = FE.ofK w.c₀ := by
  obtain ⟨a, b, c⟩ := w
  simp only at hw
  rw [hw.1, hw.2]
  rfl

theorem kl_cellEnts_K (lay : Lay) (n : ℕ) {w : FE} (hw : w.c₁ = 0 ∧ w.c₂ = 0) : KL (lay.cellEnts .K n w) := by
  rcases hc : lay.cst? n with _ | v
  · simp only [Lay.cellEnts, hc]
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw
  · simp only [Lay.cellEnts, hc]
    have e : w * FE.ofK v = FE.ofK (w.c₀ * v) := by
      have h1 : w * FE.ofK v = FE.ofK w.c₀ * FE.ofK v := congrArg (· * FE.ofK v) (isK_ofK_c0 hw)
      rw [h1]
      exact (map_mul FE.ofKRingHom w.c₀ v).symm
    rw [e]
    exact kl_single _ _

theorem argsKB_spec {r : Row} {n : ℕ} (h : argsKB r n = true) : ∀ k < n, (r.args.getD k default).ty = .K := by
  intro k hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa using this

theorem kl_argEnts (lay : Lay) (i : Inst) {k : ℕ} (hk : (i.row.args.getD k default).ty = .K) {w : FE}
    (hw : w.c₁ = 0 ∧ w.c₂ = 0) : KL (lay.argEnts i k w) := by
  unfold Lay.argEnts
  rw [hk]
  exact kl_cellEnts_K lay _ hw

theorem kl_resEnts (lay : Lay) (i : Inst) (h : i.row.ty = .K) : KL (lay.resEnts i) := by
  unfold Lay.resEnts
  rw [h]
  exact kl_cellEnts_K lay _ ⟨rfl, rfl⟩

theorem one_isK : (1 : FE).c₁ = 0 ∧ (1 : FE).c₂ = 0 := ⟨rfl, rfl⟩

theorem ofK_isK (c : FK) : (FE.ofK c).c₁ = 0 ∧ (FE.ofK c).c₂ = 0 := ⟨rfl, rfl⟩

/-- **An instance of a checked row has entries in `K`.** -/
theorem ke_instEntsX (Q : Program) (lay : Lay) (i : Inst) (h : rowNoE3B i.row = true) : KE (instEntsX Q lay i) := by
  unfold rowNoE3B at h
  unfold instEntsX
  split
  · rename_i heq
    rw [heq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have a := argsKB_spec h.1
    refine ke_append (ke_append (ke_append (ke_append (ke_append (ke_append (ke_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      refine ke_tagE ?_
    all_goals first
      | exact kl_argEnts lay i (a _ (by norm_num)) one_isK
      | exact kl_resEnts lay i h.2
      | exact kl_cellEnts_K lay _ one_isK
  · rename_i k k₀ k₁ heq
    rw [heq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have a := argsKB_spec h.1
    refine ke_append (ke_append (ke_append (ke_tagE ?_) (ke_tagE ?_)) (ke_tagE ?_)) (ke_tagE ?_)
    · exact kl_append (kl_append (kl_argEnts lay i (a 0 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 2 (by norm_num)) (ofK_isK k))) (kl_single _ _)
    · exact kl_append (kl_append (kl_argEnts lay i (a 1 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 3 (by norm_num)) (ofK_isK k))) (kl_single _ _)
    · exact kl_resEnts lay i h.2
    · exact kl_cellEnts_K lay _ one_isK
  · intro e he
    simp at he
  · rename_i hn1 hn2 hn3
    unfold instEnts
    split
    · rename_i heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_append (ke_append (ke_tagE (kl_argEnts lay i (a 0 (by norm_num)) one_isK))
        (ke_tagE (kl_argEnts lay i (a 1 (by norm_num)) one_isK)))
        (ke_tagE (kl_argEnts lay i (a 2 (by norm_num)) one_isK))) (ke_tagE (kl_resEnts lay i h.2))
    · rename_i k k' heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_tagE (kl_append (kl_append (kl_argEnts lay i (a 0 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 1 (by norm_num)) (ofK_isK k))) (kl_single _ _))) (ke_tagE (kl_resEnts lay i h.2))
    · rename_i heq
      rw [heq] at h
      have a := argsKB_spec h
      exact ke_append (ke_tagE (kl_argEnts lay i (a 1 (by norm_num)) one_isK))
        (ke_tagE (kl_argEnts lay i (a 0 (by norm_num)) one_isK))
    · rename_i heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_tagE (kl_append (kl_argEnts lay i (a 0 (by norm_num)) (ofK_isK _))
        (kl_argEnts lay i (a 1 (by norm_num)) one_isK))) (ke_tagE (kl_resEnts lay i h.2))
    · intro e he
      simp at he

theorem getD_mem_or {α : Type} (l : List α) (n : ℕ) (d : α) : l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? hn)

/-- **The auxiliary rows' entries are in `K`.** -/
theorem ke_auxEnts (lay : Lay)
    (h : (lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1) = true) :
    KE (auxEnts lay) := by
  intro e he
  simp only [auxEnts, List.mem_flatMap, List.mem_range] at he
  obtain ⟨k, -, j, -, r, -, he⟩ := he
  unfold auxRowEnts at he
  obtain ⟨op, hop, he⟩ := List.mem_flatMap.mp he
  have hrow : ∀ A ∈ lay.aux, ∀ R ∈ A.rows, ∀ o ∈ R.ops, isKB o.2.2 = true ∧ aopNoE3B o.2.1 = true := by
    intro A hA R hR o ho
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h A hA) R hR) o ho
    simpa only [Bool.and_eq_true] using this
  have hk : isKB op.2.2 = true ∧ aopNoE3B op.2.1 = true := by
    rcases getD_mem_or lay.aux k default with hA | hA
    · rcases getD_mem_or (lay.aux.getD k default).rows r default with hR | hR
      · exact hrow _ hA _ hR op hop
      · rw [hR] at hop
        exact absurd hop (List.not_mem_nil)
    · rw [hA] at hop
      exact absurd hop (List.not_mem_nil)
  have hw : op.2.2.c₁ = 0 ∧ op.2.2.c₂ = 0 := by
    simpa only [isKB, Bool.and_eq_true, decide_eq_true_eq] using hk.1
  refine ke_tagE ?_ e he
  unfold Lay.aopEnts
  split
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw
  · rename_i a heq
    have ha : a.ty = .K := by
      have := hk.2
      rw [heq] at this
      simpa [aopNoE3B] using this
    rw [ha]
    exact kl_cellEnts_K lay _ hw
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw

theorem noE3B_sound {Q : Program} {lay : Lay} (h : noE3B Q lay = true) : NoE3 Q lay := by
  simp only [noE3B, Bool.and_eq_true] at h
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, -, t, ht, rfl⟩ := (Program.mem_insts Q i).mp hi
    have hB : Q.blk b ∈ Q.blocks := by
      rw [Program.blk_eq Q hb]
      exact List.getElem_mem hb
    have hR : (Q.blk b).tpl.getD t default ∈ (Q.blk b).tpl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact List.getElem_mem ht
    have hrow : rowNoE3B (Q.inst b jf t).row = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h.1 _ hB) _ hR
    exact ke_instEntsX Q lay _ hrow e he
  · exact ke_auxEnts lay h.2 e he

/-! ## The program facts as fields (`xB` + `xB_sound`, for `Chk.ofBool` at PF-0) -/

/-- `twinsOk`'s Bool (`Program.twinsOk`, already one pass). -/
def twinsOkB (Q : Program) : Bool := Q.twinsOk

theorem twinsOkB_sound {Q : Program} (h : twinsOkB Q = true) : Q.twinsOk = true := h

/-! ## The stream and signature cells' words (RV4 M3) -/

open Lvm.Typed.K (FL)

/-- Cells `c + j` (`j < n`) are no constant and have the words `w + j` (through `FL`'s one owner search). -/
def cellsAtB (F : FL) (c w n : ℕ) : Bool :=
  (List.range n).all fun j ↦ (F.cst (c + j)).isNone && F.wordK (c + j) == w + j

/-- **Cells `c + j` (`j < n`) are no constant and have the words `w + j`.** -/
def CellsAt (lay : Lay) (c w n : ℕ) : Prop := ∀ j < n, lay.cst? (c + j) = none ∧ lay.wordK (c + j) = w + j

theorem cellsAtB_sound {Q : Program} {lay : Lay} (hlay : lay.okB Q = true) {c w n : ℕ}
    (h : cellsAtB (FL.ofLay Q lay) c w n = true) : CellsAt lay c w n := by
  intro j hj
  have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at this
  rw [K.fl_cst, K.fl_wordK Q lay hlay] at this
  exact this

/-! ### Per region (ST-2): linear in blocks + constants + regions, independent of `n` -/

/-- The first `K` input/dense region of `ds` covering `[c, c+n)`, provided no earlier `K` region meets it. -/
def firstCover (c n : ℕ) : List DReg → Option DReg
  | [] => none
  | d :: ds =>
    if (d.ty == .K && decide (d.lo ≤ c ∧ c + n ≤ d.lo + d.n)) = true then some d
    else if (d.ty == .K && decide (d.lo < c + n ∧ c < d.lo + d.n)) = true then none
    else firstCover c n ds

theorem firstCover_find (c n : ℕ) : ∀ (ds : List DReg) (d : DReg), firstCover c n ds = some d →
    ∀ j < n, ds.find? (fun d' ↦ d'.ty == .K && decide (d'.lo ≤ c + j ∧ c + j < d'.lo + d'.n)) = some d ∧
      d.lo ≤ c ∧ c + n ≤ d.lo + d.n
  | [], _, h, _, _ => by simp [firstCover] at h
  | d0 :: ds, d, h, j, hj => by
    unfold firstCover at h
    by_cases h1 : (d0.ty == .K && decide (d0.lo ≤ c ∧ c + n ≤ d0.lo + d0.n)) = true
    · rw [if_pos h1] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      refine ⟨?_, h1.2.1, h1.2.2⟩
      rw [List.find?_cons_of_pos]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨h1.1, by omega, by omega⟩
    · rw [if_neg h1] at h
      by_cases h2 : (d0.ty == .K && decide (d0.lo < c + n ∧ c < d0.lo + d0.n)) = true
      · rw [if_pos h2] at h
        cases h
      · rw [if_neg h2] at h
        obtain ⟨ih, hlo, hhi⟩ := firstCover_find c n ds d h j hj
        refine ⟨?_, hlo, hhi⟩
        rw [List.find?_cons_of_neg]
        · exact ih
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h2 ⊢
          intro hty hl
          have := h2 hty
          omega

/-- **Cells `c + j` (`j < n`) per region**: no block's `K` results and no constant region meet `[c, c+n)`; the first
`K` input/dense region meeting it covers it, has one lane, and maps `c` to `w`. -/
def cellsAtRB (lay : Lay) (c w n : ℕ) : Bool :=
  lay.blocks.all (fun B ↦ decide (B.stK + B.twK * 2 ^ B.l ≤ c ∨ c + n ≤ B.stK)) &&
    lay.cst.all (fun r ↦ decide (r.1 + r.2.length ≤ c ∨ c + n ≤ r.1)) &&
    match firstCover c n (lay.dense ++ lay.inp) with
    | some d => decide (d.lanes ≤ 1) && decide (d.bases.getD 0 0 + (c - d.lo) = w)
    | none => false

theorem cellsAtRB_sound {lay : Lay} {c w n : ℕ} (h : cellsAtRB lay c w n = true) : CellsAt lay c w n := by
  intro j hj
  simp only [cellsAtRB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hB, hC⟩, hD⟩ := h
  have hcst : lay.cst? (c + j) = none := by
    simp only [Lay.cst?, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and, not_lt]
    intro r hr h1
    have := hC r hr
    omega
  refine ⟨hcst, ?_⟩
  have hown : lay.owner? .K (c + j) = none := by
    simp only [Lay.owner?, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_and, not_lt]
    intro b hb h1
    have hm : lay.blocks.getD b default ∈ lay.blocks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      exact List.getElem_mem hb
    have := hB _ hm
    simp only [BLay.st, BLay.tw] at h1 ⊢
    omega
  split at hD
  · rename_i d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
    obtain ⟨hf, hlo, -⟩ := firstCover_find c n _ d hd j hj
    have hdr : lay.dreg? .K (c + j) = some d := hf
    simp only [Lay.wordK, hown, Lay.wordD, hdr, DReg.word, if_pos hD.1]
    omega
  · exact absurd hD (by simp)

/-- **The cell parameters**: the stream cells `[sb, sb + nS)` on the words from `bs` (the `S_flat` region), the
signature cells `[sg, sg + nG)` on the words from `bg` (the `σ` region). At PF-1: `sb`, `sg` from `NodeLay`, `bs`,
`bg` from `TyBase6`. -/
structure CellPar where
  sb : ℕ
  nS : ℕ
  bs : ℕ
  sg : ℕ
  nG : ℕ
  bg : ℕ

/-- **The stream cells' words** (`hM`, the trace reader, `ExtEq6`). -/
def StreamCells (Ti : TInst6) (c : CellPar) : Prop := CellsAt Ti.lay c.sb c.bs c.nS

/-- **The signature cells' words** (`σ'`, `σ_leaf` as stored). -/
def SigCells (Ti : TInst6) (c : CellPar) : Prop := CellsAt Ti.lay c.sg c.bg c.nG

def streamCellsB (Ti : TInst6) (c : CellPar) : Bool := cellsAtRB Ti.lay c.sb c.bs c.nS

def sigCellsB (Ti : TInst6) (c : CellPar) : Bool := cellsAtRB Ti.lay c.sg c.bg c.nG

theorem streamCellsB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true)
    (h : streamCellsB Ti c = true) : StreamCells Ti c := (fun _ ↦ cellsAtRB_sound h) hlay

theorem sigCellsB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true)
    (h : sigCellsB Ti c = true) : SigCells Ti c := (fun _ ↦ cellsAtRB_sound h) hlay

/-! ## GRD's facts as one structure -/

/-- **GRD's run-time facts**, one named field each (the M1 and M3 fields of `NodeLay.Deployed` at PF-1). -/
structure GrdFacts (Ti : TInst6) (c : CellPar) : Prop where
  wf : Ti.Q.wf = true
  twinsOk : Ti.Q.twinsOk = true
  noE3 : NoE3 Ti.Q Ti.lay
  streamCells : StreamCells Ti c
  sigCells : SigCells Ti c

/-- **All five** (the cells per region, `cellsAtRB`). -/
def grdB (Ti : TInst6) (c : CellPar) : Bool :=
  wfB Ti.Q && twinsOkB Ti.Q && noE3B Ti.Q Ti.lay && streamCellsB Ti c && sigCellsB Ti c

theorem grdB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true) (h : grdB Ti c = true) :
    GrdFacts Ti c := by
  simp only [grdB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, ht⟩, hn⟩, hs⟩, hg⟩ := h
  exact ⟨wfB_sound hw, twinsOkB_sound ht, noE3B_sound hn, streamCellsB_sound hlay hs, sigCellsB_sound hlay hg⟩

/-- The deployed cells (`Lvm6NodeDeploy`): `2^16` stream cells from `sbC`; `σ'` then `σ_leaf` as stored (`597`
each) from `sgC`; `bs`, `bg` are `TyBase6`'s (`StreamRegs6`'s witnesses). -/
def cellPar6 (bs bg : ℕ) : CellPar := ⟨sbC, 2 ^ 16, bs, sgC, 2 * 597, bg⟩

/-- **The cells at the deployed parameters**, spelled out (the forms of `hM`, the readers and `ExtEq6`). -/
theorem cells6 {Ti : TInst6} {bs bg : ℕ} (h : GrdFacts Ti (cellPar6 bs bg)) :
    (∀ j < 2 ^ 16, Ti.lay.cst? (sbC + j) = none ∧ Ti.lay.wordK (sbC + j) = bs + j) ∧
      (∀ i < 2 * 597, Ti.lay.cst? (sgC + i) = none ∧ Ti.lay.wordK (sgC + i) = bg + i) :=
  ⟨fun j hj ↦ h.streamCells j hj, fun i hi ↦ h.sigCells i hi⟩

/-- **A cell with no constant and the word `w` has `z w`.** -/
theorem memTi_cell {Ti : TInst6} {L : Lvm.M3.Lay} {pw : ℕ → FK} {p : Column L.nuMain × Column L.nuRec}
    {n w : ℕ} (hc : Ti.lay.cst? n = none) (hw : Ti.lay.wordK n = w) :
    (memTi Ti L pw p).k n = Ti.zOf L pw p.1 p.2 w := by
  simp only [memTi, memOf, hc, hw, Option.getD_none]

/-! ## `σ_leaf`'s copy rows -/

/-- **`σ_leaf` as the leaf walk reads it is `σ_leaf` as stored**, on the deployed circuit with the flag on. -/
theorem sigLeaf_of_ok {c : Ctx} {M : Mem} {lay : Lay} {p : Ptr} (h : OkAt c M (famQ6 lay) p)
    (hg : M.k (pbC + 1) = 1) : sigAtP M.k sigIl.sg = sigAt' M.k (sgC + 597) :=
  Lvm6.QD.sigLeafCopy6_spec (famQ6_parts h).2.2.2.1 hg

/-- **The same from the typed relation** (the wiring bridge `segs_of_tgoodE` at the deployed program). -/
theorem sigLeaf_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hQ : Ti.Q = progQ6 Ti.lay) (hwf : Ti.Q.wf = true)
    (htw : Ti.Q.twinsOk = true) (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L pw p))
    (hg : TGoodE Ti L pw p) (hfl : (memTi Ti L pw p).k (pbC + 1) = 1) :
    sigAtP (memTi Ti L pw p).k sigIl.sg = sigAt' (memTi Ti L pw p).k (sgC + 597) :=
  sigLeaf_of_ok (segs_of_tgoodE (famQ6 Ti.lay) nK 0 Ti L pw p hQ hwf htw hE3 hok hrd hg) hfl

end Lvm6.Node.Dep

end ScopeLvm6NodeGuardC

section ScopeLvm6NodeRun
-- New for lvm6 (WP NODE3, STARTUP ST-3). The deployed circuit built once with its outputs: `famQ6o` returns
-- `node6E`'s output cells, `Q_sig`'s pointer and `Q_sig`'s outputs, so the guard's `BITS` specs need no second run of
-- `node6E`/`qlink6`. Additive (PFW rule 3): `famQ6`, `progQ6`, `pS` are unchanged; the equations tie them.


/-!
# One build of the deployed circuit (`famQ6o`, WP NODE3 / STARTUP ST-3)

* **`famQ6o lay`**: `famQ6 lay`'s families in the same order, with a `getPtr` before `Q_sig` and the outputs
  returned: `⟨o, ps, so⟩` (`node6E`'s cells, `Q_sig`'s pointer, `qsig6`'s outputs).
* **`famQ6o_segs`**: its segments at every pointer are `famQ6 lay`'s; **`progQ6_eq_o`**: `progQ6 lay` is
  `toProgramF nK 0 (famQ6o lay)`, so the program (and the blob) is the same.
* **`famQ6o_ps`**, **`famQ6o_so`**, **`famQ6o_o`**: the returned pointer is `pS lay p`, the outputs are
  `qsig6 sigI sigIl sbC (pS lay p)`'s and `n6 lay p`'s.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QD Lvm6.Node Lvm6.QK Lvm.QSig
open Lvm6.Q (qlink6 opensP17 qsig6)

/-- What one build of the deployed circuit hands the guard. -/
structure FamOut where
  /-- `node6E`'s output cells. -/
  o : NodeOutE
  /-- `Q_sig`'s pointer. -/
  ps : Ptr
  /-- `qsig6`'s outputs. -/
  so : SigOut × WalkC

/-- **The deployed circuit with its outputs** (`famQ6`'s families, same order). -/
def famQ6o (lay : Lay) : BM FamOut :=
  node6E (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦
    layerLink >>= fun _ ↦ getPtr >>= fun ps ↦ qsig6 sigI sigIl sbC >>= fun so ↦
      sigLeafCopy6 dstC (sgC + 597) (pbC + 1) >>= fun _ ↦ ccGo o lay ccbC gateC >>= fun _ ↦ pure ⟨o, ps, so⟩

/-! ## `BM`'s monad laws (as function equalities, so `simp` rewrites under binders without unfolding pointers) -/

theorem bm_bind_assoc {α β γ : Type} (m : BM α) (f : α → BM β) (g : β → BM γ) :
    (m >>= f) >>= g = m >>= fun x ↦ f x >>= g := by
  funext p
  simp only [bind_apply, List.append_assoc, Ptr.adv_append]

theorem bm_pure_bind {α β : Type} (a : α) (f : α → BM β) : ((pure a : BM α) >>= f) = f a := by
  funext p
  simp only [bind_apply, pure_apply, Ptr.adv_nil, List.nil_append]

theorem bm_getPtr_bind {β : Type} (m : BM β) : (getPtr >>= fun _ ↦ m) = m := by
  funext p
  simp only [bind_apply, getPtr, Ptr.adv_nil, List.nil_append]

theorem bm_bind_pure_unit (m : BM Unit) : (m >>= fun _ ↦ (pure () : BM Unit)) = m := by
  funext p
  simp only [bind_apply, pure_apply, List.append_nil]

/-- **`famQ6o` with its outputs dropped is `famQ6`.** -/
theorem famQ6o_unit (lay : Lay) : (famQ6o lay >>= fun _ ↦ (pure () : BM Unit)) = famQ6 lay := by
  simp only [famQ6o, famQ6, famR, bm_bind_assoc, bm_pure_bind, bm_getPtr_bind, bm_bind_pure_unit]

theorem famQ6o_segs (lay : Lay) (p : Ptr) : (famQ6o lay p).2 = (famQ6 lay p).2 := by
  rw [← famQ6o_unit lay, bind_apply]
  simp only [pure_apply, List.append_nil]

/-- **The same program** (and blob). -/
theorem progQ6_eq_o (lay : Lay) : progQ6 lay = Lvm.VF.toProgramF nK 0 (famQ6o lay) := by
  unfold progQ6 Lvm.VF.toProgramF
  rw [famQ6o_segs]

theorem fst_bind {α β : Type} (m : BM α) (f : α → BM β) (p : Ptr) :
    ((m >>= f) p).1 = (f (m p).1 (p.adv (m p).2)).1 := rfl

/-- `famQ6o`'s output, by steps along its binds (no evaluation of the families). -/
theorem famQ6o_out (lay : Lay) (p : Ptr) :
    (famQ6o lay p).1 = ⟨(n6 lay p).1, pS lay p, (qsig6 sigI sigIl sbC (pS lay p)).1⟩ := by
  unfold famQ6o
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only [getPtr]
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only
  rw [fst_bind]
  try dsimp only [pure_apply]
  simp only [pS, pL, n6, Ptr.adv_nil]

theorem famQ6o_ps (lay : Lay) (p : Ptr) : (famQ6o lay p).1.ps = pS lay p := by
  rw [famQ6o_out]

theorem famQ6o_so (lay : Lay) (p : Ptr) : (famQ6o lay p).1.so = (qsig6 sigI sigIl sbC (pS lay p)).1 := by
  rw [famQ6o_out]

theorem famQ6o_o (lay : Lay) (p : Ptr) : (famQ6o lay p).1.o = (n6 lay p).1 := by
  rw [famQ6o_out]

end Lvm6.Node.Dep

end ScopeLvm6NodeRun

section ScopeLvm6NodeCellsAux
-- New for lvm6 (WP N4-cells). The auxiliary rows under the `E2` relation: season 1's `lh_auxRow` (K-only,
-- `WiringRel`) lifted to the coordinate-split relation `WiringRelX`, hence (through `wiringRelT_iff` and
-- `wiringRelE_iff`) to `TGoodE`; then NODE3's `PowRowsHold` from `TGoodE` and the layout's PoW blocks.


/-!
# Auxiliary rows from `TGoodE` (WP N4-cells, target 1)

* **`lhx_ents_at_aux`**: at an auxiliary slot, the coordinate-split entries (`entsX`) are the row's own
  (`lh_ents_at_aux` with `instEntsX`; `lhx_instEntsX_slot` places every instance entry at a constraint slot).
* **`lhx_auxRow`**: `WiringRelX` gives `ARowHolds` of every auxiliary row at every iteration (coordinate `1` of
  the relation; matrices `4, 5` have no auxiliary entry, `auxRowEnts_o'`).
* **`auxRow_of_tgoodE`**: the same from `TGoodE` (with `Ti.Ok`, `NoE3`).
* **`PowAuxIn lay`** (layout fact; the exporter's `specOf` puts `powBlk a.2 (base k) a.1` for every
  `a ∈ powAns` into `lay.aux`): every PoW answer has a block in the layout.
* **`powRowsHold_of_tgoodE`**: `PowRowsHold Ti.lay (Ti.zOf …)` from `TGoodE` and `PowAuxIn Ti.lay`.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- **At an auxiliary slot only its row has entries** (the eight matrices). -/
theorem lhx_ents_at_aux {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k r j : ℕ} (hk : k < lay.aux.length)
    (hr : r < (lay.aux.getD k default).rows.length) (hj : j < 2 ^ (lay.aux.getD k default).l) (o : ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) =
      (auxRowEnts lay k r j).filter (·.o == o) := by
  obtain ⟨c, hc, hcl⟩ := lh_aux_chunk hlay hk hr
  have hinst : (Q.insts.flatMap (instEntsX Q lay)).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
    have hcon := (lhx_instEntsX_slot Q lay _ he).2
    have hx : e.x = lay.slot b t jf := (lhx_instEntsX_slot Q lay _ he).1
    obtain ⟨c', hcr, hx1, hl⟩ := lh_con_chunk hlay hb ht hcon
    unfold Lay.slot at hx
    rw [hcr] at hx
    have := (lh_slotR_inj hlay hx1 hc (hl ▸ hjf) (hcl ▸ hj) (hx.symm.trans hp.2)).1
    have : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
    (clear hb hc hcl hcon hcr he hi hj hjf hk hl hlay hp hr ht hx hx1; omega)
  have haux : ∀ k' < lay.aux.length, ∀ j' < 2 ^ (lay.aux.getD k' default).l,
      ∀ r' < (lay.aux.getD k' default).rows.length, ¬ (k' = k ∧ j' = j ∧ r' = r) →
        (auxRowEnts lay k' r' j').filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    intro k' hk' j' hj' r' hr' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    unfold auxRowEnts at he
    obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨-, h2, -⟩ := lh_mem_tagE he
    obtain ⟨c', hc', hcl'⟩ := lh_aux_chunk hlay hk' hr'
    have := lh_slotR_inj hlay hc' hc (hcl' ▸ hj') (hcl ▸ hj) (h2.symm.trans hp.2)
    exact hne ⟨by (clear * - this; omega), this.2.2, this.2.1⟩
  rw [entsX, List.filter_append, hinst, List.nil_append, auxEnts]
  simp only [List.filter_flatMap]
  rw [lh_flatMap_single _ k _ hk fun k' hk' hne ↦ ?_]
  · rw [lh_flatMap_single _ j _ hj fun j' hj' hne ↦ ?_]
    · rw [lh_flatMap_single _ r _ hr fun r' hr' hne ↦ haux k hk j hj r' hr' fun h ↦ hne h.2.2]
      refine List.filter_congr fun e he ↦ ?_
      unfold auxRowEnts at he
      obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
      have h2 : e.x = lay.auxSlot k r j := (lh_mem_tagE he).2.1
      simp only [h2, beq_self_eq_true, Bool.and_true]
    · rw [List.flatMap_eq_nil_iff]
      intro r' hr'
      exact haux k hk j' hj' r' (List.mem_range.mp hr') fun h ↦ hne h.2.1
  · rw [List.flatMap_eq_nil_iff]
    intro j' hj'
    rw [List.flatMap_eq_nil_iff]
    intro r' hr'
    exact haux k' hk' j' (List.mem_range.mp hj') r' (List.mem_range.mp hr') fun h ↦ hne h.1

/-- **An auxiliary row holds** at every iteration under the coordinate-split relation. -/
theorem lhx_auxRow (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (hone : z lay.one = 1)
    (h : WiringRelX Q lay z) {k r j : ℕ} (hk : k < lay.aux.length) (hj : j < 2 ^ (lay.aux.getD k default).l)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) := by
  have h4 : ∀ o, 4 ≤ o → (auxRowEnts lay k r j).filter (·.o == o) = [] := fun o ho ↦
    List.filter_eq_nil_iff.mpr fun e he hp ↦ by
      have := auxRowEnts_o' hlay k r j e he
      simp only [beq_iff_eq] at hp
      omega
  have := (h (lay.auxSlot k r j)).1
  simp only [relX0, lhx_matZX_eq, lhx_ents_at_aux hlay hk hr hj, h4 4 (le_refl _), h4 5 (by omega)] at this
  simp only [lh_auxVal hone] at this
  have e0 : lh_val z [] = 0 := by simp [lh_val]
  rw [e0, zero_mul, add_zero] at this
  exact this

end Lvm.Typed

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE_iff)

/-- **The auxiliary rows hold on a good pair** (`TGoodE` at `E2`, the instance check, no `E3` row). -/
theorem auxRow_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    {k r j : ℕ} (hk : k < Ti.lay.aux.length) (hj : j < 2 ^ (Ti.lay.aux.getD k default).l)
    (hr : r < (Ti.lay.aux.getD k default).rows.length) :
    ARowHolds Ti.lay (Ti.zOf L pw p.1 p.2) j ((Ti.lay.aux.getD k default).rows.getD r default) := by
  have hone : Ti.zOf L pw p.1 p.2 Ti.lay.one = 1 := by
    unfold TInst6.zOf
    rw [hok.2]
  have hT := (wiringRelE_iff hok.1 hE3).mp hg
  exact lhx_auxRow Ti.Q Ti.lay _ hok.1 hone ((wiringRelT_iff Ti.Q Ti.lay hok.1 _).mp hT) hk hj hr

/-- Every row of an auxiliary block of the layout holds at iteration `0`. -/
theorem blkRows_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    {b : ABlk} (hb : b ∈ Ti.lay.aux) : ∀ r ∈ b.rows, ARowHolds Ti.lay (Ti.zOf L pw p.1 p.2) 0 r := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hgk : Ti.lay.aux.getD k default = Ti.lay.aux[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have h := auxRow_of_tgoodE Ti L pw p hok hE3 hg (k := k) (r := i) (j := 0) hk (by positivity)
    (by rw [hgk]; exact hi)
  rw [hgk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  exact h

/-- **The layout carries the PoW blocks** (the exporter's `specOf`: `powBlk a.2 (base k) a.1` for the `k`-th
answer of `powAns`). A static fact of the deployed layout. -/
def PowAuxIn (lay : Lay) : Prop := ∀ a ∈ powAns, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux

/-- **`PowRowsHold` from the relation** and the layout's PoW blocks. -/
theorem powRowsHold_of_tgoodE (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (hok : Ti.Ok) (hE3 : NoE3 Ti.Q Ti.lay) (hg : TGoodE Ti L pw p)
    (hpow : PowAuxIn Ti.lay) : PowRowsHold Ti.lay (Ti.zOf L pw p.1 p.2) := by
  intro a ha
  obtain ⟨bw, hb⟩ := hpow a ha
  exact ⟨bw, blkRows_of_tgoodE Ti L pw p hok hE3 hg hb⟩

end Lvm6.Node.Dep

end ScopeLvm6NodeCellsAux

section ScopeLvm6NodeFacts


set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-- **What the circuit's relation gives at a node** (`x`, `q`), for the phases `Φ` and the readers. -/
def NodeFacts6 (Φ : Phases) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack) : Prop :=
  ∃ (Ti : TInst6) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) (ws : List Word) (N B : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K),
    -- the program, the guard's static facts, the relation
    Ti.Q = progQ6 Ti.lay ∧ Ti.Q.wf = true ∧ Ti.Q.twinsOk = true ∧ NoE3 Ti.Q Ti.lay ∧ Ti.Ok ∧
    ReaddOk Ti.Q (memTi Ti L pw p) ∧ TGoodE Ti L pw p ∧
    -- `childLink6`'s inputs
    QIn6 physicalPlan opensP17 lay6 ws (memTi Ti L pw p) ∧ ws.length = 2 ^ 16 ∧ GInj N ∧
    (ctxOf Ti.Q).cells .K ≤ N ∧ sbC + 2 ^ 16 ≤ N ∧
    (∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) ∧
    (memTi Ti L pw p).k sigI.flag = 1 ∧ SigKSin sigI (memTi Ti L pw p).k ∧
    SigBits sigI (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L pw p).k ∧
    (memTi Ti L pw p).k sigIl.flag = 1 ∧ SigKSinC sigIl (memTi Ti L pw p).k ∧
    SigBitsC sigIl (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.2.pa (memTi Ti L pw p).k ∧
    Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi Ti L pw p) ∧
    -- the PoW rows
    PowRowsHold Ti.lay (Ti.zOf L pw p.1 p.2) ∧
    -- the node's sponge rows and digest cells (CB-4)
    B ≤ 3072 ∧ Lvm.KG.OutRel 12 25 ks Yl ∧
    Lvm.KG.SpongeLink 12 (rowsBK2 B 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X) ∧
    B = Lvm.KSponge.nBlk (hashedLen6 P6) ∧
    (∀ i < 3072, ∀ l < 17, (Mx i l).toBitVec.toNat = lw ws (17 * i + l)) ∧
    (∀ l < 4, (memTi Ti L pw p).k (sigI.md + l) = FK.ofBF64 (Yl l (B - 1))) ∧
    -- the decision
    F6 Φ P17 (digAt (memTi Ti L pw p).k sigI.vk) (reassemble6 P6 (semanticTrace ws))
      (accOf P17 (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws)) = true ∧
    -- the readers
    digAt (memTi Ti L pw p).k sigI.vk = x.vk ∧ digAt (memTi Ti L pw p).k sigI.cL = x.c' ∧
    trOf q = physicalTrace ws ∧ σOf q = sigAt' (memTi Ti L pw p).k sigI.sg ∧
    σlOf q = sigAtP (memTi Ti L pw p).k sigIl.sg

end Lvm6.Node.Dep

end ScopeLvm6NodeFacts

section ScopeLvm6GspGrd
-- New for lvm6 (GSP, guard speed): GRD's `grdB` with its template walks in one pass each. `wfB` took `tw .K`,
-- `tw .E` of every block twice (the template walk's arguments and `Ptr.advBs`) and advanced the row pointer through
-- a one-segment list; `noE3B` builds `List.range n` per row. The twins count by matching (`Lvm6GspRows`). No
-- statement changes.



/-!
# `grdBH` (`grdB`)

* `advR` (**`advR_eq`**), `typeOkF` (**`typeOkF_eq`**), `rowOkH` (**`rowOkH_eq`**: `rowOkC` at counters), `tplOkLH`,
  `blocksOkLH` (**`blocksOkLH_eq`**), `wfBH`
  (**`wfBH_eq : wfBH Q = wfB Q`**).
* `argsKH` (**`argsKH_eq : argsKH r.args n = argsKB r n`**), `rowNoE3BH`, `noE3BH` (**`noE3BH_eq`**).
* `twinsTplH`, `twinsOkBH` (**`twinsOkBH_eq`**): the twin check by matching.
* **`grdBH_eq : grdBH Ti c = grdB Ti c`**.
* The auxiliary rows once: `auxOkX` (**`auxOkX_eq`**), **`okBX_eq : okBX lay Q = (lay.okB Q && auxN lay.aux)`**;
  `tplOkLN`, `blocksOkLN`, `wfBN` (**`wfBN_eq : wfBN Q = (wfBH Q && noE3Rows Q)`**: one walk of the templates);
  `grdBX` (`grdBH` without `auxN`, `wfBN` for `wfBH`, `noE3Rows`), **`grdB_of_grdBX : auxN Ti.lay.aux = true → grdBX Ti c = true → grdB Ti c = true`**.
-/

set_option autoImplicit false

namespace Lvm6.Gsp

open Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6.Node.Dep
open Lvm6.Ty (TInst6)

/-! ## `wfB` -/

/-- The pointer after one row. -/
def advR (c : Ptr) (r : Row) : Ptr := ⟨c.k + wF .K r, c.e + wF .E r⟩

theorem advR_eq (c : Ptr) (r : Row) : advR c r = c.adv [.row r] := by
  simp [advR, Ptr.adv, segsW_eq_sum, Seg.w, wF_eq]

/-- `cl τ` from its two values. -/
def clAt (k e : ℕ) : Ty → ℕ
  | .K => k
  | .E => e

/-- Every operand is a `K` cell (`ts.all (· == .K)` on the operands' memories). -/
def allK : List Addr → Bool
  | [] => true
  | a :: as => (match a.ty with | .K => true | .E => false) && allK as

theorem allK_eq : ∀ as : List Addr, allK as = (as.map (·.ty)).all (· == .K)
  | [] => rfl
  | a :: as => by
    rw [allK, allK_eq as, List.map_cons, List.all_cons]
    cases a.ty <;> rfl

/-- `Row.typeOk` without the list of memories (but for `loadE`, `readd`). -/
def typeOkF (r : Row) : Bool :=
  match r.op with
  | .muladd => r.args.length == 3 && (r.ty == .E || allK r.args)
  | .lin .. => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .assert0 => r.args.length == 2
  | .loadE => r.args.map (·.ty) == [.K, .K, .K] && r.ty == .E
  | .fixmul => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .readd .. => r.args.map (·.ty) == [.K]
  | .e2 f _ => r.args.length == f.arity && allK r.args && r.ty == .K

theorem typeOkF_eq (r : Row) : typeOkF r = r.typeOk := by
  obtain ⟨op, ty, args⟩ := r
  cases op <;> simp only [typeOkF, Row.typeOk, allK_eq, List.length_map]

/-- `rowOkC` at the cells `clAt k e` defined before the row. -/
def rowOkH (k e : ℕ) (dims : List ℕ) (tK tE : ℕ) (r : Row) : Bool :=
  typeOkF r &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (twOf tK tE a.ty) < clAt k e a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ clAt k e r.ty)
  | _ => true

theorem rowOkH_eq (p c : Ptr) (dims : List ℕ) (tK tE : ℕ) (r : Row) :
    rowOkH (p.k + c.k) (p.e + c.e) dims tK tE r = rowOkC (fun τ ↦ p.at τ + c.at τ) dims (twOf tK tE) r := by
  have e : clAt (p.k + c.k) (p.e + c.e) = fun τ ↦ p.at τ + c.at τ := by
    funext τ
    cases τ <;> rfl
  simp only [rowOkH, rowOkC, typeOkF_eq, e]
  rfl

/-- `tplOkL`, the cells defined before the row as two counters (from `p`). -/
def tplOkLH (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs => rowOkH k e dims tK tE r && tplOkLH dims tK tE (k + wF .K r) (e + wF .E r) rs

theorem tplOkLH_eq (p : Ptr) (dims : List ℕ) (tK tE : ℕ) :
    ∀ (c : Ptr) (rs : List Row), tplOkLH dims tK tE (p.k + c.k) (p.e + c.e) rs = tplOkL p dims tK tE c rs
  | _, [] => rfl
  | c, r :: rs => by
    rw [tplOkLH, tplOkL, rowOkH_eq, ← advR_eq, ← tplOkLH_eq p dims tK tE (advR c r) rs]
    simp only [advR, Nat.add_assoc]

/-- `blocksOkL`, each block's counts once. -/
def blocksOkLH : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLH B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLH ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs

theorem blocksOkLH_eq : ∀ (p : Ptr) (bs : List Block), blocksOkLH p bs = blocksOkL p bs
  | _, [] => rfl
  | p, B :: bs => by
    have e : (⟨p.k + B.tw .K * B.size, p.e + B.tw .E * B.size⟩ : Ptr) = p.advBs [B] := by simp [Ptr.advBs]
    have h := tplOkLH_eq p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl
    simp only [Nat.add_zero] at h
    simp only [blocksOkLH, blocksOkL, cntF_eq, h, e, blocksOkLH_eq _ bs]

/-- **`wfB`, the counts in one pass.** -/
def wfBH (Q : Program) : Bool := blocksOkLH ⟨Q.nInK, Q.nInE⟩ Q.blocks

theorem wfBH_eq (Q : Program) : wfBH Q = wfB Q := blocksOkLH_eq _ _

/-! ## `noE3B` -/

/-- Operands `0 … n-1` of `as` are `K` cells (past the end: the default operand, a `K` cell). -/
def argsKH : List Addr → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => true
  | a :: as, n + 1 => a.ty == .K && argsKH as n

theorem argsKH_getD : ∀ (as : List Addr) (n : ℕ),
    argsKH as n = (List.range n).all fun k ↦ (as.getD k default).ty == .K
  | as, 0 => by cases as <;> rfl
  | [], n + 1 => by
    rw [argsKH, eq_comm, List.all_eq_true]
    intro _ _
    rfl
  | a :: as, n + 1 => by
    rw [argsKH, argsKH_getD as n, List.range_succ_eq_map, List.all_cons, List.all_map]
    rfl

theorem argsKH_eq (r : Row) (n : ℕ) : argsKH r.args n = argsKB r n := argsKH_getD r.args n

/-- `rowNoE3B` with `argsKH`. -/
def rowNoE3BH (r : Row) : Bool :=
  match r.op with
  | .muladd => argsKH r.args 3 && r.ty == .K
  | .lin _ _ => argsKH r.args 2 && r.ty == .K
  | .assert0 => argsKH r.args 2
  | .fixmul => argsKH r.args 2 && r.ty == .K
  | .e2 .mul false => argsKH r.args 6 && r.ty == .K
  | .e2 (.lin _ _ _) false => argsKH r.args 4 && r.ty == .K
  | _ => true

theorem rowNoE3BH_eq (r : Row) : rowNoE3BH r = rowNoE3B r := by
  obtain ⟨op, ty, args⟩ := r
  rcases op with _ | _ | _ | _ | _ | _ | ⟨f, h⟩
  all_goals try (simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]; done)
  all_goals cases f <;> cases h <;> simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]

theorem rowNoE3BH_fun : rowNoE3BH = rowNoE3B := funext rowNoE3BH_eq

/-- **`noE3B`, without index lists.** -/
def noE3BH (Q : Program) (lay : Lay) : Bool :=
  Q.blocks.all (fun B ↦ B.tpl.all rowNoE3BH) &&
    lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1

theorem noE3BH_eq (Q : Program) (lay : Lay) : noE3BH Q lay = noE3B Q lay := by
  simp only [noE3BH, noE3B, rowNoE3BH_fun]

/-! ## `twinsOk` -/

/-- `twinsTpl` by matching on the row (no `Option` of the twin built per row). -/
def twinsTplH : List Row → Bool
  | [] => true
  | [r] =>
    match r.op with
    | .e2 _ _ => false
    | _ => true
  | r :: r' :: rs =>
    match r.op with
    | .e2 f false => r'.op == .e2 f true && r'.args == r.args && r'.ty == r.ty && twinsTplH rs
    | .e2 _ true => false
    | _ => twinsTplH (r' :: rs)

theorem twinsTplH_eq : ∀ rs : List Row, twinsTplH rs = twinsTpl rs
  | [] => rfl
  | [r] => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h => cases h <;> rfl
    | _ => rfl
  | r :: r' :: rs => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h =>
      cases h
      · simp [twinsTplH, twinsTpl, Op.twin?, twinsTplH_eq rs]
      · rfl
    | _ => simp [twinsTplH, twinsTpl, Op.twin?, Op.isHi, twinsTplH_eq (r' :: rs)]

/-- **`Program.twinsOk`** with `twinsTplH`. -/
def twinsOkBH (Q : Program) : Bool := Q.blocks.all fun B ↦ twinsTplH B.tpl

theorem twinsOkBH_eq (Q : Program) : twinsOkBH Q = twinsOkB Q := by
  simp only [twinsOkBH, twinsOkB, Program.twinsOk, twinsTplH_eq]

/-! ## The auxiliary rows walked once for `okB` and `noE3B` -/

theorem all_and2 {α : Type} (l : List α) (p q : α → Bool) :
    (l.all fun x ↦ p x && q x) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, List.all_cons, ih]
    cases p a <;> cases q a <;> simp

/-- `noE3B`'s auxiliary part. -/
def auxN (As : List ABlk) : Bool :=
  As.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1

theorem auxN_cons (A : ABlk) (As : List ABlk) :
    auxN (A :: As) = ((A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1) && auxN As) := rfl

theorem and_shuffle (a n c r m : Bool) : ((a && n) && c && (r && m)) = ((a && c && r) && (n && m)) := by
  cases a <;> cases n <;> cases c <;> cases r <;> cases m <;> rfl

theorem and_pull (x a n : Bool) : (x && (a && n)) = ((x && a) && n) := by
  cases x <;> cases a <;> cases n <;> rfl

theorem and_swap_right (p n y : Bool) : ((p && n) && y) = ((p && y) && n) := by
  cases p <;> cases n <;> cases y <;> rfl

/-- `auxOkH` and `auxN` in one walk of the auxiliary rows. -/
def auxOkX (G : ℕ → List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    (let m := 2 ^ A.l - 1
     A.rows.all fun r ↦ r.ops.all fun e ↦
      (decide (e.1 < 4) && aopFitsM m e.2.1) && (isKB e.2.2 && aopNoE3B e.2.1)) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkX G (k + 1) As

theorem auxOkX_eq (G : ℕ → List XChunk) :
    ∀ (k : ℕ) (As : List ABlk), auxOkX G k As = (auxOkH G k As && auxN As)
  | _, [] => rfl
  | k, A :: As => by
    rw [auxOkX, auxOkX_eq G (k + 1) As, auxOkH, auxN_cons]
    simp only [all_and2]
    exact and_shuffle _ _ _ _ _

/-- **`Lay.okB` and `noE3B`'s auxiliary part**, the auxiliary rows walked once. -/
def okBX (lay : Lay) (Q : Program) : Bool :=
  let G := grpX lay.xs
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkH lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkX (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOkH lay.cst lay.nInK lay.blocks Q.blocks

theorem okBX_eq (lay : Lay) (Q : Program) : okBX lay Q = (lay.okB Q && auxN lay.aux) := by
  rw [← okBH_eq]
  simp only [okBX, okBH, auxOkX_eq]
  rw [and_pull _ _ (auxN lay.aux)]
  repeat rw [and_swap_right _ (auxN lay.aux)]

/-! ## `grdB` -/

/-- **`grdB`, its walks in one pass each.** -/
def grdBH (Ti : TInst6) (c : CellPar) : Bool :=
  wfBH Ti.Q && twinsOkBH Ti.Q && noE3BH Ti.Q Ti.lay && streamCellsB Ti c && sigCellsB Ti c

theorem grdBH_eq (Ti : TInst6) (c : CellPar) : grdBH Ti c = grdB Ti c := by
  rw [grdBH, grdB, wfBH_eq, twinsOkBH_eq, noE3BH_eq]

/-- `noE3B`'s template part. -/
def noE3Rows (Q : Program) : Bool := Q.blocks.all fun B ↦ B.tpl.all rowNoE3BH

theorem and_swap4 (a n r m : Bool) : ((a && n) && (r && m)) = ((a && r) && (n && m)) := by
  cases a <;> cases n <;> cases r <;> cases m <;> rfl

/-- `tplOkLH` and `rowNoE3BH` in one walk. -/
def tplOkLN (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs =>
    (rowOkH k e dims tK tE r && rowNoE3BH r) && tplOkLN dims tK tE (k + wF .K r) (e + wF .E r) rs

theorem tplOkLN_eq (dims : List ℕ) (tK tE : ℕ) :
    ∀ (k e : ℕ) (rs : List Row), tplOkLN dims tK tE k e rs = (tplOkLH dims tK tE k e rs && rs.all rowNoE3BH)
  | _, _, [] => rfl
  | k, e, r :: rs => by
    rw [tplOkLN, tplOkLH, List.all_cons, tplOkLN_eq dims tK tE _ _ rs, and_swap4]

/-- `blocksOkLH` and `noE3Rows` in one walk. -/
def blocksOkLN : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLN B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLN ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs

theorem blocksOkLN_eq : ∀ (p : Ptr) (bs : List Block),
    blocksOkLN p bs = (blocksOkLH p bs && bs.all fun B ↦ B.tpl.all rowNoE3BH)
  | _, [] => rfl
  | p, B :: bs => by
    simp only [blocksOkLN, blocksOkLH, List.all_cons, tplOkLN_eq, blocksOkLN_eq _ bs, and_swap4]

/-- **`wfB` and `noE3B`'s template part**, one walk of the templates. -/
def wfBN (Q : Program) : Bool := blocksOkLN ⟨Q.nInK, Q.nInE⟩ Q.blocks

theorem wfBN_eq (Q : Program) : wfBN Q = (wfBH Q && noE3Rows Q) := blocksOkLN_eq _ _

/-- **`grdB` but `noE3B`'s auxiliary part** (`auxN`, walked by `okBX`), the templates walked once for `wfB` and
`noE3B`. -/
def grdBX (Ti : TInst6) (c : CellPar) : Bool :=
  wfBN Ti.Q && twinsOkBH Ti.Q && streamCellsB Ti c && sigCellsB Ti c

theorem grdB_of_grdBX {Ti : TInst6} {c : CellPar} (ha : auxN Ti.lay.aux = true) (h : grdBX Ti c = true) :
    grdB Ti c = true := by
  rw [← grdBH_eq]
  simp only [auxN] at ha
  simp only [grdBX, grdBH, wfBN_eq, noE3BH, noE3Rows, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.1.1.2, ha⟩, h.1.2⟩, h.2⟩

end Lvm6.Gsp

end ScopeLvm6GspGrd

section ScopeLvm6NodeGuardB
-- New for lvm6 (WP NODE3, phase 2). The deployed layout's facts N4-cells needs, as run-time Bools for the static
-- guard (`staticOk6`) with soundness lemmas: the PoW blocks, the QLT constants, the `PUB` cells, and the stream and
-- signature cells carrying no public word.






/-!
# Layout facts as guard Bools (WP NODE3)

Each Bool is evaluated on the deployed layout once per process. Each soundness lemma states the fact in the form
N4-cells' `Lvm6NodeCells` takes, spelled out:
* **`powAuxInB`/`powAuxInB_sound`** (N4-cells' `PowAuxIn`): every PoW answer `(q, g)` of `powAns` has a block
  `powBlk g bw q` among the layout's auxiliary blocks. `bw` is read off the block (`blkBw`).
* **`qltCstB`/`qltCstB_sound`** (`QltCst`): the layout's constants are `[(zC, [0]), (qtC, qltData6 P6 lay6)]`.
* **`pubCellsB`/`pubCellsB_sound`** (`PubCells`): cell `pbC + l` (`l < 2^10`) is no constant, its word is
  `pubBase + l`, and that word is `PUB`.
* **`noPubB`/`noPubB_sound`** (the readers' condition, `memTi_pw`): the stream cells `sbC + j` (`j < 2^18`), the `σ'`
  cells `sgC + i` and the `σ_leaf` cells `dstC + i` (`i < 597`) have no `PUB` word.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.Q2
open Lvm6.Ty (TInst6)

/-- Two auxiliary blocks with the same height and rows are equal. -/
theorem ablk_eq {b b' : ABlk} (hl : b.l = b'.l) (hr : b.rows.map ARow.ops = b'.rows.map ARow.ops) : b = b' := by
  obtain ⟨l, rs⟩ := b
  obtain ⟨l', rs'⟩ := b'
  have hinj : Function.Injective ARow.ops := fun a c h ↦ by
    cases a
    cases c
    simp only at h
    rw [h]
  have e : rs = rs' := List.map_injective_iff.mpr hinj hr
  simp only at hl
  rw [hl, e]

/-- The bit-word base of a PoW block (its first row's first operand). -/
def blkBw (b : ABlk) : ℕ :=
  match b.rows.head? with
  | some r => match r.ops.head? with
    | some (_, .word w _, _) => w
    | _ => 0
  | none => 0

/-- Block `b` is `powBlk g bw q` for its own `bw`. -/
def isPowBlkB (g q : ℕ) (b : ABlk) : Bool :=
  decide (b.l = (powBlk g (blkBw b) q).l) && decide (b.rows.map ARow.ops = (powBlk g (blkBw b) q).rows.map ARow.ops)

/-- **The PoW blocks are in the layout**, by position: aux block `k` is `powAns[k]`'s (G0: one comparison per
entry, not one per aux block). -/
def powAuxInB (lay : Lay) : Bool :=
  decide (powAns.length ≤ lay.aux.length) && (powAns.zip lay.aux).all fun p ↦ isPowBlkB p.1.2 p.1.1 p.2

/-- A positional check over `ps.zip l` gives, for each `a ∈ ps`, a matching element of `l`. -/
theorem zip_all_exists {α β : Type} {ps : List α} {l : List β} {f : α × β → Bool} (hl : ps.length ≤ l.length)
    (h : (ps.zip l).all f = true) : ∀ a ∈ ps, ∃ b ∈ l, f (a, b) = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hz : (ps[i], l[i]'(by omega)) ∈ ps.zip l := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp only [List.length_zip]; omega, by simp⟩
  exact ⟨_, List.getElem_mem _, List.all_eq_true.mp h _ hz⟩

theorem powAuxInB_sound {lay : Lay} (h : powAuxInB lay = true) :
    ∀ a ∈ powAns, ∃ bw, powBlk a.2 bw a.1 ∈ lay.aux := by
  intro a ha
  simp only [powAuxInB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, hb, hp⟩ := zip_all_exists h.1 h.2 a ha
  simp only [isPowBlkB, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨blkBw b, ablk_eq hp.1 hp.2 ▸ hb⟩

/-- **The QLT constants.** -/
def qltCstB (lay : Lay) : Bool := decide (lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)])

theorem qltCstB_sound {lay : Lay} (h : qltCstB lay = true) :
    lay.cst = [(zC, [0]), (qtC, Lvm6.Q.qltData6 P6 lay6)] := of_decide_eq_true h

/-- A region of `Ti.lay.yregs` covers the words `[w, w + n)` with a source `P` accepts. -/
def coverB (Ti : TInst6) (w n : ℕ) (P : YSrc → Bool) : Bool :=
  Ti.lay.yregs.any fun r ↦ decide (r.base ≤ w ∧ w + n ≤ r.base + 2 ^ r.log) && P r.src

theorem src_of_coverB {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) {w n : ℕ} {P : YSrc → Bool}
    (h : coverB Ti w n P = true) {j : ℕ} (hj : j < n) : ∃ s, Ti.src? (w + j) = some s ∧ P s = true := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨r.src, src?_of_mem hd hr (by omega), hc.2⟩

/-- **The `PUB` cells** (STARTUP ST-2, per region: GRD's `cellsAtRB` for the cells and the words, the `PUB` region
covering the words on pairwise disjoint regions). -/
def pubCellsB (Ti : TInst6) : Bool :=
  yDisjB Ti.lay.yregs && cellsAtRB Ti.lay pbC (Lvm6.QD.pubBase Ti) (2 ^ 10) &&
    coverB Ti (Lvm6.QD.pubBase Ti) (2 ^ 10) (· == .pub)

theorem pubCellsB_sound {Ti : TInst6} (hlay : Ti.lay.okB Ti.Q = true) (h : pubCellsB Ti = true) :
    ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧ Ti.lay.wordK (pbC + l) = Lvm6.QD.pubBase Ti + l ∧
      Ti.src? (Lvm6.QD.pubBase Ti + l) = some .pub := by
  have _ := hlay
  intro l hl
  simp only [pubCellsB, Bool.and_eq_true] at h
  obtain ⟨⟨hd, hc⟩, hv⟩ := h
  obtain ⟨h1, h2⟩ := cellsAtRB_sound hc l hl
  obtain ⟨s, hs, hp⟩ := src_of_coverB hd hv hl
  simp only [beq_iff_eq] at hp
  exact ⟨h1, h2, hp ▸ hs⟩

/-- Cells `[c, c + n)` carry words outside `PUB` (per region: their words from `wordK c` on, covered by a non-`PUB`
region). -/
def notPubRB (Ti : TInst6) (c n : ℕ) : Bool :=
  cellsAtRB Ti.lay c (Ti.lay.wordK c) n && coverB Ti (Ti.lay.wordK c) n (· != .pub)

theorem notPubRB_sound {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) {c n : ℕ} (h : notPubRB Ti c n = true) :
    ∀ j < n, Ti.src? (Ti.lay.wordK (c + j)) ≠ some .pub := by
  intro j hj
  simp only [notPubRB, Bool.and_eq_true] at h
  rw [(cellsAtRB_sound h.1 j hj).2]
  obtain ⟨s, hs, hp⟩ := src_of_coverB hd h.2 hj
  rw [hs]
  simp only [bne_iff_ne, ne_eq] at hp
  intro e
  exact hp (Option.some.inj e)

/-- **The stream, `σ'` and `σ_leaf` cells carry no public word** (STARTUP ST-2: per region, no word loop). -/
def noPubB (Ti : TInst6) : Bool :=
  yDisjB Ti.lay.yregs && notPubRB Ti sbC (2 ^ 16) && notPubRB Ti sgC 597 && notPubRB Ti dstC 597

theorem noPubB_sound {Ti : TInst6} (hlay : Ti.lay.okB Ti.Q = true) (h : noPubB Ti = true) :
    (∀ j < 2 ^ 16, Ti.src? (Ti.lay.wordK (sbC + j)) ≠ some .pub) ∧
      (∀ i < 597, Ti.src? (Ti.lay.wordK (sgC + i)) ≠ some .pub) ∧
      (∀ i < 597, Ti.src? (Ti.lay.wordK (dstC + i)) ≠ some .pub) := by
  have _ := hlay
  simp only [noPubB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hd, h1⟩, h2⟩, h3⟩ := h
  exact ⟨notPubRB_sound hd h1, notPubRB_sound hd h2, notPubRB_sound hd h3⟩

/-- **The node layout's facts** (the four above). -/
def nodeLayB (Ti : TInst6) : Bool := powAuxInB Ti.lay && qltCstB Ti.lay && pubCellsB Ti && noPubB Ti

end Lvm6.Node.Dep

end ScopeLvm6NodeGuardB
