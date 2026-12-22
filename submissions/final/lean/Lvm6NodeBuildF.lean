import LvmVFastQ
import LvmE2QWKit
import Lvm6NodeDeploy

section
-- Lvm6BuildF
-- New for lvm6 (WP ST-5, STARTUP): a fast builder monad and its one bridge to `BM`. Additive: no existing
-- definition or statement changes.

/-!
# A fast builder (`Lvm6.BF`, WP ST-5)

`BM α = Ptr → α × List Seg` computes, in every `bind`, the pointer after the first gadget from its segments
(`Ptr.adv`, two passes) and appends its segments (`++`, one copy). A segment is therefore traversed once per
enclosing `bind` in which it is on the left, and `mapB f (a :: as)` puts `mapB f as` on the left: the build is
quadratic in every `mapB` list and linear in the nesting depth.

* **`FM α = St → α × St`**: the state monad over `St` = the pointer, the blocks closed so far and the open glue
  run; `bind` is the state monad's, so a segment is pushed once (grouped on the spot, `out_pushAll`) and the
  pointer advanced by its own width.
* **`lift m`**: run a `BM` gadget and push its segments (one pass). **`mapBF`**: `mapB` as a loop.
* **`Rep mF m`** (`mF` *represents* `m`): `mF` from any state returns `m`'s output and the state with `m`'s
  segments pushed. **The bridge**: `rep_lift`, `rep_pure`, `rep_bind`, `rep_getPtr`, `rep_mapB` (the monad
  homomorphism, proved once) and `toProgramB_eq : Rep mF m → toProgramB nK nE mF = toProgramF nK nE m`.
  A fast twin is `m`'s text with `lift` at the leaves; its `Rep` follows from these lemmas (no gadget semantics
  is reproved).
* **`toProgramB`**: `toProgramF` on the state's blocks (no grouping pass).

Everything here is a loop or tail-recursive (the badge's stack is the default 8 MB).
-/

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2

/-! ## The state and the monad -/

/-- `groupAuxN`'s step (`groupF` = `close` of the right fold of `gStep`). -/
def gStep : Seg → List Row × Nat × List Block → List Row × Nat × List Block
  | .row r, g =>
    if decide (glueCap ≤ g.2.1) then
      ([r], 1, if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2)
    else (r :: g.1, g.2.1 + 1, g.2.2)
  | .blk B, g => ([], 0, B :: (if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2))

/-- The blocks of a fold state: the open glue run (if any) first. -/
def close (g : List Row × Nat × List Block) : List Block := if g.1.isEmpty then g.2.2 else ⟨[], g.1⟩ :: g.2.2

/-- **The glue blocks of a run of rows** given newest first (`groupF` of the run, by a left fold). -/
def flush (run : List Row) : List Block := close (run.foldl (fun g r ↦ gStep (.row r) g) ([], 0, []))

/-- The builder state: the allocation pointer, the blocks closed so far, and the current glue run (newest row
first). Segments are grouped as they are pushed (`groupF`'s blocks, no second pass). -/
structure St where
  /-- The next free cells. -/
  p : Ptr
  /-- The blocks before the current glue run. -/
  blks : Array Block
  /-- The current glue run's rows, newest first. -/
  run : List Row

/-- Push one segment: advance the pointer by its widths; a row joins the run, a block closes it. -/
@[inline] def St.push (s : St) (x : Seg) : St :=
  match x with
  | .row r => ⟨⟨s.p.k + x.w .K, s.p.e + x.w .E⟩, s.blks, r :: s.run⟩
  | .blk B => ⟨⟨s.p.k + x.w .K, s.p.e + x.w .E⟩, (s.blks ++ flush s.run).push B, []⟩

/-- The blocks of a state (the run closed). -/
def St.out (s : St) : List Block := s.blks.toList ++ flush s.run

/-- Push the segments in order (tail-recursive). -/
def pushAll : St → List Seg → St
  | s, [] => s
  | s, x :: xs => pushAll (s.push x) xs

/-- **The fast builder**: a state transformer over `St`. -/
def FM (α : Type) : Type := St → α × St

/-- The state monad's `bind`. -/
@[inline] def FM.bind {α β : Type} (m : FM α) (f : α → FM β) : FM β := fun s =>
  let r := m s
  f r.1 r.2

instance : Monad FM where
  pure x := fun s => (x, s)
  bind := FM.bind

/-- **A `BM` gadget in `FM`**: run it at the state's pointer and push its segments. -/
@[inline] def lift {α : Type} (m : BM α) : FM α := fun s =>
  let r := m s.p
  (r.1, pushAll s r.2)

/-- The current pointer. -/
@[inline] def getPtrF : FM Ptr := fun s => (s.p, s)

/-- `mapB` as a loop: `f` on every element in order, the outputs collected (reversed, then reversed back). -/
def mapBGo {α β : Type} (f : α → FM β) : List α → List β → St → List β × St
  | [], acc, s => (acc.reverse, s)
  | a :: as, acc, s =>
    let r := f a s
    mapBGo f as (r.1 :: acc) r.2

/-- **`mapB` in `FM`.** -/
@[inline] def mapBF {α β : Type} (f : α → FM β) (l : List α) : FM (List β) := mapBGo f l []

/-! ## Representation -/

/-- **`mF` represents `m`**: from every state, `m`'s output and the state with `m`'s segments pushed. -/
def Rep {α : Type} (mF : FM α) (m : BM α) : Prop :=
  ∀ s : St, mF s = ((m s.p).1, pushAll s (m s.p).2)

theorem pushAll_append : ∀ (s : St) (l₁ l₂ : List Seg), pushAll s (l₁ ++ l₂) = pushAll (pushAll s l₁) l₂
  | _, [], _ => rfl
  | s, x :: xs, l₂ => pushAll_append (s.push x) xs l₂

theorem pushAll_p : ∀ (s : St) (l : List Seg), (pushAll s l).p = s.p.adv l
  | s, [] => by simp [pushAll]
  | s, x :: xs => by
    rw [pushAll, pushAll_p (s.push x) xs, Ptr.adv_cons]
    cases x <;> rfl

theorem bind_def {α β : Type} (m : FM α) (f : α → FM β) (s : St) : (m >>= f) s = f (m s).1 (m s).2 := rfl

theorem pure_def {α : Type} (a : α) (s : St) : (pure a : FM α) s = (a, s) := rfl

/-! ## The homomorphism (proved once) -/

theorem rep_lift {α : Type} (m : BM α) : Rep (lift m) m := fun _ ↦ rfl

theorem rep_pure {α : Type} (a : α) : Rep (pure a : FM α) (pure a : BM α) := fun _ ↦ rfl

theorem rep_getPtr : Rep getPtrF getPtr := fun _ ↦ rfl

theorem rep_bind {α β : Type} {mF : FM α} {m : BM α} {fF : α → FM β} {f : α → BM β} (hm : Rep mF m)
    (hf : ∀ a, Rep (fF a) (f a)) : Rep (mF >>= fF) (m >>= f) := by
  intro s
  rw [bind_def, hm s, hf _ _, bind_apply, pushAll_p, pushAll_append]

theorem rep_mapBGo {α β : Type} {fF : α → FM β} {f : α → BM β} (hf : ∀ a, Rep (fF a) (f a)) :
    ∀ (l : List α) (acc : List β) (s : St),
      mapBGo fF l acc s = (acc.reverse ++ (mapB f l s.p).1, pushAll s (mapB f l s.p).2)
  | [], acc, s => by simp [mapBGo, mapB, pure_apply, pushAll]
  | a :: as, acc, s => by
    have e1 : mapBGo fF (a :: as) acc s = mapBGo fF as ((fF a s).1 :: acc) (fF a s).2 := rfl
    rw [e1, hf a s, rep_mapBGo hf as, pushAll_p]
    simp only [mapB, bind_apply, pure_apply, List.append_nil, pushAll_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem rep_mapB {α β : Type} {fF : α → FM β} {f : α → BM β} (hf : ∀ a, Rep (fF a) (f a)) (l : List α) :
    Rep (mapBF fF l) (mapB f l) := by
  intro s
  rw [mapBF, rep_mapBGo hf]
  simp

/-- `Rep` is closed under equal gadgets (to move along a definition's equation). -/
theorem Rep.of_eq {α : Type} {mF : FM α} {m m' : BM α} (h : Rep mF m) (e : m = m') : Rep mF m' := e ▸ h

/-! ## `BM`'s monad laws (function equalities) -/

theorem bm_bind_assoc {α β γ : Type} (m : BM α) (f : α → BM β) (g : β → BM γ) :
    (m >>= f) >>= g = m >>= fun x ↦ f x >>= g := by
  funext p
  simp only [bind_apply, List.append_assoc, Ptr.adv_append]

theorem bm_pure_bind {α β : Type} (a : α) (f : α → BM β) : ((pure a : BM α) >>= f) = f a := by
  funext p
  simp only [bind_apply, pure_apply, Ptr.adv_nil, List.nil_append]

theorem bm_bind_pure {α : Type} (m : BM α) : (m >>= fun x ↦ (pure x : BM α)) = m := by
  funext p
  simp only [bind_apply, pure_apply, List.append_nil]

theorem bm_bind_pure_unit (m : BM Unit) : (m >>= fun _ ↦ (pure () : BM Unit)) = m := by
  funext p
  simp only [bind_apply, pure_apply, List.append_nil]

/-! ## Left-recursive loops (`L (n + 1) = L n >>= …`) as forward loops -/

/-- `step i, …, step (i + k − 1)`, right-nested. -/
def stepsR (step : ℕ → BM Unit) (i : ℕ) : ℕ → BM Unit
  | 0 => pure ()
  | k + 1 => step i >>= fun _ ↦ stepsR step (i + 1) k

theorem stepsR_snoc (step : ℕ → BM Unit) : ∀ (k i : ℕ),
    (stepsR step i k >>= fun _ ↦ step (i + k)) = stepsR step i (k + 1)
  | 0, i => by simp only [stepsR, bm_pure_bind, Nat.add_zero, bm_bind_pure_unit]
  | k + 1, i => by
    rw [stepsR, bm_bind_assoc, show i + (k + 1) = i + 1 + k by omega]
    simp only [stepsR_snoc step k (i + 1)]
    rfl

/-- **A left-recursive `Unit` loop is the forward sequence of its steps.** -/
theorem leftU_eq {L : ℕ → BM Unit} {step : ℕ → BM Unit} (h0 : L 0 = pure ())
    (hs : ∀ n, L (n + 1) = L n >>= fun _ ↦ step n) : ∀ n, L n = stepsR step 0 n
  | 0 => h0
  | n + 1 => by rw [hs, leftU_eq h0 hs n, ← stepsR_snoc step n 0, Nat.zero_add]

/-- `k` steps from `i` as a loop. -/
def forUGo (step : ℕ → FM Unit) : ℕ → ℕ → St → Unit × St
  | 0, _, s => ((), s)
  | k + 1, i, s => forUGo step k (i + 1) (step i s).2

/-- **`step 0, …, step (n − 1)` in `FM`.** -/
@[inline] def forUF (step : ℕ → FM Unit) (n : ℕ) : FM Unit := forUGo step n 0

theorem rep_stepsR {step : ℕ → BM Unit} {stepF : ℕ → FM Unit} (hf : ∀ i, Rep (stepF i) (step i)) :
    ∀ (k i : ℕ), Rep (forUGo stepF k i) (stepsR step i k)
  | 0, _ => rep_pure ()
  | k + 1, i => rep_bind (hf i) fun _ ↦ rep_stepsR hf k (i + 1)

theorem rep_forU {L : ℕ → BM Unit} {step : ℕ → BM Unit} {stepF : ℕ → FM Unit} (h0 : L 0 = pure ())
    (hs : ∀ n, L (n + 1) = L n >>= fun _ ↦ step n) (hf : ∀ i, Rep (stepF i) (step i)) (n : ℕ) :
    Rep (forUF stepF n) (L n) := (rep_stepsR hf n 0).of_eq (leftU_eq h0 hs n).symm

theorem mapB_append {α β : Type} (f : α → BM β) : ∀ (l₁ l₂ : List α),
    mapB f (l₁ ++ l₂) = mapB f l₁ >>= fun a ↦ mapB f l₂ >>= fun b ↦ pure (a ++ b)
  | [], l₂ => by simp only [List.nil_append, mapB, bm_pure_bind, bm_bind_pure]
  | x :: xs, l₂ => by
    simp only [List.cons_append, mapB, mapB_append f xs l₂, bm_bind_assoc, bm_pure_bind]

/-- **A left-recursive accumulation (`ps ++ [p]`) is `mapB` over the range.** -/
theorem leftAcc_eq {β : Type} {L : ℕ → BM (List β)} {step : ℕ → BM β} (h0 : L 0 = pure [])
    (hs : ∀ n, L (n + 1) = L n >>= fun ps ↦ step n >>= fun p ↦ pure (ps ++ [p])) :
    ∀ n, L n = mapB step (List.range n)
  | 0 => h0
  | n + 1 => by
    rw [hs, leftAcc_eq h0 hs n, List.range_succ, mapB_append]
    simp only [mapB, bm_bind_assoc, bm_pure_bind]

theorem rep_leftAcc {β : Type} {L : ℕ → BM (List β)} {step : ℕ → BM β} {stepF : ℕ → FM β}
    (h0 : L 0 = pure []) (hs : ∀ n, L (n + 1) = L n >>= fun ps ↦ step n >>= fun p ↦ pure (ps ++ [p]))
    (hf : ∀ i, Rep (stepF i) (step i)) (n : ℕ) : Rep (mapBF stepF (List.range n)) (L n) :=
  (rep_mapB hf _).of_eq (leftAcc_eq h0 hs n).symm

/-! ## The program -/

theorem groupAuxN_foldr : ∀ δ : List Seg, Lvm.VF.groupAuxN δ = δ.foldr gStep ([], 0, [])
  | [] => rfl
  | .row r :: δ => by rw [Lvm.VF.groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl
  | .blk B :: δ => by rw [Lvm.VF.groupAuxN, List.foldr_cons, ← groupAuxN_foldr δ]; rfl

theorem groupF_foldr (δ : List Seg) : Lvm.VF.groupF δ = close (δ.foldr gStep ([], 0, [])) := by
  unfold Lvm.VF.groupF close
  rw [List.foldr_toArray, ← Lvm.VF.groupAuxN_foldr, groupAuxN_foldr]

theorem gStep_row_tail (r : Row) (g : List Row × Nat × List Block) (X : List Block) :
    gStep (.row r) (g.1, g.2.1, g.2.2 ++ X) =
      ((gStep (.row r) g).1, (gStep (.row r) g).2.1, (gStep (.row r) g).2.2 ++ X) := by
  obtain ⟨a, n, b⟩ := g
  simp only [gStep]
  split_ifs <;> simp

/-- Rows fold into the third component's front only: what lies behind it is carried. -/
theorem rows_foldr_tail (X : List Block) : ∀ rows : List Row,
    (rows.map Seg.row).foldr gStep ([], 0, X) =
      (((rows.map Seg.row).foldr gStep ([], 0, [])).1, ((rows.map Seg.row).foldr gStep ([], 0, [])).2.1,
        ((rows.map Seg.row).foldr gStep ([], 0, [])).2.2 ++ X)
  | [] => rfl
  | r :: rows => by
    simp only [List.map_cons, List.foldr_cons]
    rw [rows_foldr_tail X rows]
    exact gStep_row_tail _ _ _

theorem close_tail (g : List Row × Nat × List Block) (X : List Block) :
    close (g.1, g.2.1, g.2.2 ++ X) = close g ++ X := by
  unfold close
  split_ifs <;> simp

theorem flush_eq (run : List Row) : flush run = Lvm.VF.groupF (run.reverse.map Seg.row) := by
  rw [groupF_foldr, flush, List.foldr_map, List.foldr_reverse]

/-- **A block closes the run**: `groupF (rows ++ B :: δ) = groupF rows ++ B :: groupF δ`. -/
theorem groupF_rows_blk (rows : List Row) (B : Block) (δ : List Seg) :
    Lvm.VF.groupF (rows.map Seg.row ++ .blk B :: δ) =
      Lvm.VF.groupF (rows.map Seg.row) ++ B :: Lvm.VF.groupF δ := by
  rw [groupF_foldr, groupF_foldr, groupF_foldr, List.foldr_append, List.foldr_cons]
  have e : gStep (.blk B) (δ.foldr gStep ([], 0, [])) = ([], 0, B :: close (δ.foldr gStep ([], 0, []))) := rfl
  rw [e, rows_foldr_tail, close_tail]

/-- **Grouping as you push**: the state's blocks after pushing `δ` are its blocks before with the run and
`δ` grouped. -/
theorem out_pushAll : ∀ (δ : List Seg) (s : St),
    (pushAll s δ).out = s.blks.toList ++ Lvm.VF.groupF (s.run.reverse.map Seg.row ++ δ)
  | [], s => by simp [pushAll, St.out, flush_eq]
  | .row r :: δ, s => by
    rw [pushAll, out_pushAll δ]
    simp [St.push, List.reverse_cons, List.map_append, List.append_assoc]
  | .blk B :: δ, s => by
    rw [pushAll, out_pushAll δ, groupF_rows_blk]
    simp [St.push, flush_eq, List.append_assoc]

/-- **`toProgramF` on a fast gadget.** -/
def toProgramB {α : Type} (nInK nInE : Nat) (m : FM α) : Program :=
  let bs := (m ⟨⟨nInK, nInE⟩, #[], []⟩).2.out
  ⟨nInK, nInE, bs, (List.range bs.length).filter fun b => (bs.getD b default).dims.isEmpty⟩

/-- **The bridge**: a fast gadget representing `m` builds `m`'s program. -/
theorem toProgramB_eq {α : Type} {mF : FM α} {m : BM α} (h : Rep mF m) (nInK nInE : Nat) :
    toProgramB nInK nInE mF = Lvm.VF.toProgramF nInK nInE m := by
  unfold toProgramB Lvm.VF.toProgramF
  rw [h, out_pushAll]
  simp

end Lvm6.BF

end

-- New for lvm6 (WP ST-5, STARTUP). The deployed program built by the fast builder: `progQ6F lay`, with
-- `progQ6F_eq : progQ6F lay = progQ6 lay`. Additive: `famQ6`, `progQ6` and every gadget are unchanged.

/-!
# `progQ6F` (WP ST-5)

GST timed `progQ6 lay` at ≈ 3 s, CC's part (`ccGo`) at 2.2–2.6 s. The cost is `BM`'s `bind` (module doc of
`Lvm6BuildF`) at the gadgets whose left operand is large: `mapB` over the positions (`valsGenW`, `valsGen`,
`fpGen`; `t = 110` at level 0), the left-recursive loops of `posGen` (`boolsG`, `lanesG`, `posCells`), the
claim batch `wBatchG` (53 gadgets) and the four nested `glueGW` around it, and the family spine itself.

Each twin below is its gadget's text in `FM`, with `lift` at the leaves (gadgets whose own cost is small) and
the twins in place of the hot gadgets. Its `rep_…` lemma is the gadget's `Rep`, from `Lvm6BuildF`'s
homomorphism lemmas only (`rep_bind`, `rep_lift`, `rep_pure`, `rep_mapB`, `rep_forU`, `rep_leftAcc`): no gadget
semantics is reproved and no statement changes. **`progQ6F_eq`** is the only bridge to `progQ6`.
-/

set_option autoImplicit false

namespace Lvm6.BF

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm6 Lvm6.QC Lvm6.Node Lvm6.Node.Dep

/-! ## Positions (`posGen`) -/

/-- `boolsG` as a loop. -/
def boolsGF (B : ℕ) (gate : Cell) (n : ℕ) : FM Unit := forUF (fun i ↦ lift (boolG (kc (B + i)) gate)) n

theorem rep_boolsG (B : ℕ) (gate : Cell) (n : ℕ) : Rep (boolsGF B gate n) (boolsG B gate n) :=
  rep_forU rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) n

/-- `lanesG` as a loop. -/
def lanesGF (B : ℕ) (gate : Cell) (dd : ℕ → C2) (n : ℕ) : FM Unit :=
  forUF (fun i ↦ lift (laneG B (128 * i) (dd i).re gate >>= fun _ ↦ laneG B (128 * i + 64) (dd i).im gate)) n

theorem rep_lanesG (B : ℕ) (gate : Cell) (dd : ℕ → C2) (n : ℕ) :
    Rep (lanesGF B gate dd n) (lanesG B gate dd n) :=
  rep_forU rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) n

/-- `posCells` as `mapB` over the range, in `FM`. -/
def posCellsF (B h c t : ℕ) : FM (List Cell) :=
  mapBF (fun k ↦ lift (posCell B (128 * (k / c) + h * (k % c)) h)) (List.range t)

theorem rep_posCells (B h c t : ℕ) : Rep (posCellsF B h c t) (posCells B h c t) :=
  rep_leftAcc rfl (fun _ ↦ rfl) (fun _ ↦ rep_lift _) t

/-- **`posGen`'s twin.** -/
def posGenF (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : FM (List Cell) :=
  boolsGF B gate (128 * (kq + 1)) >>= fun _ ↦ lanesGF B gate (dsAt ds) (kq + 1) >>= fun _ ↦ posCellsF B h c t

theorem rep_posGen (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) :
    Rep (posGenF B h c kq t ds gate) (posGen B h c kq t ds gate) :=
  rep_bind (rep_boolsG _ _ _) fun _ ↦ rep_bind (rep_lanesG _ _ _ _) fun _ ↦ rep_posCells _ _ _ _

/-! ## The class constants, once per process -/

section Consts

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- The diagonal `W_i(e_i)`, `i = i₀ … i₀ + k − 1`, carrying the table row `r = wRow n i` (one `wStep` a level). -/
def wDiagGo (n : ℕ) : ℕ → ℕ → List K → List K → List K
  | 0, _, _, acc => acc.reverse
  | k + 1, i, r, acc => wDiagGo n k (i + 1) (wStep i r) (r.getD i 0 :: acc)

theorem wDiagGo_eq (n : ℕ) : ∀ (k i : ℕ) (acc : List K),
    wDiagGo n k i (wRow n i) acc = acc.reverse ++ (List.range k).map fun j ↦ (wRow n (i + j)).getD (i + j) 0
  | 0, i, acc => by simp [wDiagGo]
  | k + 1, i, acc => by
    have e : wStep i (wRow n i) = wRow n (i + 1) := rfl
    rw [wDiagGo, e, wDiagGo_eq n k (i + 1), List.range_succ_eq_map]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons, List.map_map,
      Nat.add_zero]
    congr 2
    refine List.map_congr_left fun j _ ↦ ?_
    have h : i + 1 + j = i + j.succ := by omega
    simp only [Function.comp_apply, h]

/-- **The diagonal is `cW`** (`n²` field products instead of `Σ i²` per call). -/
theorem wDiag_eq (n : ℕ) : wDiagGo n n 0 (wRow n 0) [] = (List.range n).map cW := by
  rw [wDiagGo_eq]
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [wRow_getD n i (by omega) i hi', cW_eq]

/-- The table size: every call site has `n ≤ 20` (levels `max (ko + 2) ℓ` = 20, 16, 12, 8; final 8, 4). -/
def cWN : ℕ := 20

/-- `W_i(e_i)⁻¹` for `i < cWN` as data (printed by the ST-5 probe from `(cW i)⁻¹`). Untrusted: `invChk`
keeps an entry only if its product with `W_i(e_i)` is `1` (one product instead of an inversion, ≈ 1.9 ms). -/
def cWInvLit : List ℕ :=
  [1, 9223372036854775803, 16566595158504539616, 12911735938760240710, 2125028155691853901,
    4204569583749220094, 6707278589741703265, 1511496419735272010, 8683548997371710969, 120515905832802472,
    10797586625038654684, 5944514742312431224, 18149037763096777334, 15307119890373185988,
    18218058313307988331, 14663487748577323313, 4781568082007774283, 7330356837328886549,
    13911455371512638823, 16617999719419028343]

/-- `c⁻¹` from a candidate `d`: `d` if `c·d = 1`, else computed. -/
def invChk (c d : K) : K := if c * d == 1 then d else c⁻¹

theorem invChk_eq (c d : K) : invChk c d = c⁻¹ := by
  unfold invChk
  split
  · rename_i h
    exact (inv_eq_of_mul_eq_one_right (eq_of_beq h)).symm
  · rfl

/-- **`W_i(e_i)` and its inverse for `i < cWN`**: a closed constant, evaluated once at initialisation. -/
def cWTab : List (K × K) :=
  (wDiagGo cWN cWN 0 (wRow cWN 0) []).mapIdx fun i c ↦ (c, invChk c (K.ofBits (cWInvLit.getD i 0)))

/-- `(W_i(e_i), W_i(e_i)⁻¹)`: the table's entry, or computed past its end. -/
def cWP (i : ℕ) : K × K := if h : i < cWTab.length then cWTab[i] else (cW i, (cW i)⁻¹)

theorem cWP_eq (i : ℕ) : cWP i = (cW i, (cW i)⁻¹) := by
  unfold cWP
  split
  · rename_i h
    simp only [cWTab, wDiag_eq, List.getElem_mapIdx, List.getElem_map, List.getElem_range, invChk_eq]
  · rfl

end Consts

/-- **`wConsts`' twin**, from the table. -/
def wConstsF (z : C2) (n : ℕ) : FM (List C2 × List C2) :=
  mapBF (fun i ↦ lift (kConst (cWP i).1 z)) (List.range n) >>= fun cs ↦
    mapBF (fun i ↦ lift (kConst (cWP i).2 z)) (List.range n) >>= fun ci ↦ pure (cs, ci)

theorem rep_wConsts (z : C2) (n : ℕ) : Rep (wConstsF z n) (wConsts z n) :=
  rep_bind (rep_mapB (fun i ↦ by simp only [cWP_eq]; exact rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun i ↦ by simp only [cWP_eq]; exact rep_lift _) _) fun _ ↦ rep_pure _

/-- **`valsPre`'s twin.** -/
def valsPreF (κ ℓ : ℕ) (gate : Cell) : FM (C2 × C2 × (List C2 × List C2)) :=
  lift (g2Zero ⟨gate, gate⟩) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦ wConstsF z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z, one, k)

theorem rep_valsPre (κ ℓ : ℕ) (gate : Cell) : Rep (valsPreF κ ℓ gate) (valsPre κ ℓ gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_wConsts _ _) fun _ ↦ rep_pure _

/-- **`fpPre`'s twin.** -/
def fpPreF (κ ℓ : ℕ) (gate : Cell) : FM (C2 × C2 × (List C2 × List C2)) :=
  lift (g2Zero ⟨gate, gate⟩) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦ wConstsF z (fpN κ ℓ) >>= fun k ↦
    pure (z, one, k)

theorem rep_fpPre (κ ℓ : ℕ) (gate : Cell) : Rep (fpPreF κ ℓ gate) (fpPre κ ℓ gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_wConsts _ _) fun _ ↦ rep_pure _

/-! ## Values (`valsGenW`, `valsGen`/`fvGen`, `fpGen`) -/

/-- **`foldG`'s twin** (the round's `mapB` as a loop). -/
def foldGF (z x : C2) : ℕ → List RndC → List C2 → FM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => lift (g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α) >>= fun cc ↦
      mapBF (fun u ↦ lift (g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z))) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldGF z x j rc.tail ls'

theorem rep_foldG (z x : C2) : ∀ (j : ℕ) (rc : List RndC) (ls : List C2), Rep (foldGF z x j rc ls) (foldG z x j rc ls)
  | 0, _, _ => rep_pure _
  | j + 1, _, _ => rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
      rep_foldG z x j _ _

/-- **`valAtW`'s twin** (one position). -/
def valAtWF (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) : FM (C2 × List C2) :=
  lift (vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩) >>= fun ws ↦
  mapBF (fun i ↦ lift (nStep z (k.2.getD i z) (ws.getD i z))) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapBF (fun s ↦ lift (novG z one nws s)) (List.range ℓ) >>= fun novs ↦
  lift (g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z))) >>= fun d ↦
  lift (g2Mul (nws.getD κ z) d z) >>= fun hv ↦
  foldGF z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  lift (g2Add fv hv) >>= fun o ↦ pure (o, nws)

theorem rep_valAtW (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Rep (valAtWF z one k zz ℓ κ rc hi pc r) (valAtW z one k zz ℓ κ rc hi pc r) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_foldG _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

/-- **`valAt`'s twin** (one position, CCV). -/
def valAtF (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC) (hi : List C2)
    (pc : Cell) (r : List (Option ℕ)) : FM C2 :=
  lift (vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩) >>= fun ws ↦
  mapBF (fun i ↦ lift (nStep z (k.2.getD i z) (ws.getD i z))) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapBF (fun s ↦ lift (novG z one nws s)) (List.range ℓ) >>= fun novs ↦
  lift (g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z))) >>= fun d ↦
  lift (g2Mul (nws.getD κ z) d z) >>= fun hv ↦
  foldGF z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  lift (g2Add fv hv)

theorem rep_valAt (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC)
    (hi : List C2) (pc : Cell) (r : List (Option ℕ)) :
    Rep (valAtF z one k zz ℓ κ rc hi pc r) (valAt z one k zz ℓ κ rc hi pc r) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
    rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_foldG _ _ _ _ _) fun _ ↦ rep_lift _

/-- **`valsGenW`'s twin.** -/
def valsGenWF (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : FM (List C2 × List (List C2)) :=
  valsPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ valAtWF e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length) >>= fun prs ↦ pure (prs.map Prod.fst, prs.map Prod.snd)

theorem rep_valsGenW (zz : Bool) (h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) :
    Rep (valsGenWF zz h ℓ κ rc hi ps rows gate) (valsGenW zz h ℓ κ rc hi ps rows gate) :=
  rep_bind (rep_valsPre _ _ _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_valAtW _ _ _ _ _ _ _ _ _ _) _) fun _ ↦
    rep_pure _

/-- **`fvGen`'s twin** (`valsGen false … []`). -/
def fvGenF (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell) :
    FM (List C2) :=
  valsPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ valAtF e.1 e.2.1 e.2.2 false ℓ κ rc [] (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)

theorem rep_fvGen (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ)))
    (gate : Cell) : Rep (fvGenF h ℓ κ rc ps rows gate) (fvGen h ℓ κ rc ps rows gate) :=
  rep_bind (rep_valsPre _ _ _) fun _ ↦ rep_mapB (fun _ ↦ rep_valAt _ _ _ _ _ _ _ _ _ _) _

/-- **`fpGen`'s twin.** -/
def fpGenF (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) : FM (List C2) :=
  fpPreF κ ℓ gate >>= fun e ↦
    mapBF (fun k ↦ lift (fpAt e.1 e.2.1 e.2.2 ℓ κ sc (ps.getD k gate))) (List.range ps.length)

theorem rep_fpGen (κ ℓ : ℕ) (sc : List C2) (ps : List Cell) (gate : Cell) :
    Rep (fpGenF κ ℓ sc ps gate) (fpGen κ ℓ sc ps gate) :=
  rep_bind (rep_fpPre _ _ _) fun _ ↦ rep_mapB (fun _ ↦ rep_lift _) _

def fpGenHorner10F (sc : List C2) (ps : List Cell) (gate : Cell) : FM (List C2) :=
  lift (fpPre10 gate) >>= fun e ↦
    mapBF (fun k ↦ lift (fpAtHorner10 e.1 e.2 sc (ps.getD k gate))) (List.range ps.length)

theorem rep_fpGenHorner10 (sc : List C2) (ps : List Cell) (gate : Cell) :
    Rep (fpGenHorner10F sc ps gate) (fpGenHorner10 sc ps gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_mapB (fun _ ↦ rep_lift _) _

/-! ## Levels -/

/-- **`levelGenW`'s twin**, over twins of its two gadget arguments. -/
def levelGenWF {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → FM (List Cell))
    (valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      FM (List C2 × List (List C2)))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    FM (List RndC × TailOutC × List (List C2)) :=
  lift (roundsGen g ℓ a gate) >>= fun rc ↦
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) j) gate >>= fun ps ↦
  valsGW rc ((List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)) ps
    (openRows lev wdI (tailOpenAt nh ko kq lvN (a + 27 * ℓ) - 4) t) gate >>= fun r ↦
  pure (rc, ⟨(List.range nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j),
    List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9) j),
    ld2 (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko), ps,
    ansAt (a + 27 * ℓ + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1) (kq + 1), r.1⟩, r.2)

theorem rep_levelGenW {kq : ℕ} (nh ko t : ℕ) {posGF : (Fin (kq + 1) → C2) → Cell → FM (List Cell)}
    {posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell)}
    {valsGWF : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      FM (List C2 × List (List C2))}
    {valsGW : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell →
      BM (List C2 × List (List C2))}
    (hpos : ∀ ds gate, Rep (posGF ds gate) (posG ds gate))
    (hvals : ∀ rc hi ps rows gate, Rep (valsGWF rc hi ps rows gate) (valsGW rc hi ps rows gate))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) :
    Rep (levelGenWF nh ko t posGF valsGWF g ℓ lev wdI lvN a gate)
      (levelGenW nh ko t posG valsGW g ℓ lev wdI lvN a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (hpos _ _) fun _ ↦ rep_bind (hvals _ _ _ _ _) fun _ ↦ rep_pure _

/-- **`levCall`'s twin.** -/
def levCallF (I : Inp) (B j : ℕ) (gate : Cell) : FM (List RndC × TailOutC × List (List C2)) :=
  let q := lp j
  levelGenWF q.ℓ q.ko q.t (posGenF (bOf B j) q.h q.c q.kq q.t) (valsGenWF (j == 0) q.h q.ℓ (q.ko + 1)) (P17.lvl j).gFold q.ℓ
    (P17.lvl j) (wdOf j) (P17.lvl (j + 1)).lv (I.aL j) gate

theorem rep_levCall (I : Inp) (B j : ℕ) (gate : Cell) : Rep (levCallF I B j gate) (levCall I B j gate) := by
  unfold levCallF levCall
  try dsimp only
  exact rep_levelGenW _ _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ _ ↦ rep_valsGenW _ _ _ _ _ _ _ _ _)
    _ _ _ _ _ _ _

/-! ## The weight cell (`wBatchG`, `glueGW`) and the final level -/

/-- **`wBatchG`'s twin.** -/
def wBatchGF (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2) (gate : Cell) :
    FM C2 :=
  mapBF (fun G ↦ lift (G (τ ++ rc.map (·.α)) gate)) Gs >>= fun ws ↦ lift (g2Zero lc) >>= fun z ↦
    lift (Lvm6.QC.hornerG z lc ws)

theorem rep_wBatchG (Gs : List (List C2 → Cell → BM C2)) (lc : C2) (rc : List RndC) (τ : List C2)
    (gate : Cell) : Rep (wBatchGF Gs lc rc τ gate) (wBatchG Gs lc rc τ gate) :=
  rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_lift _

/-- **`glueGW`'s twin**, over a twin of the previous weight gadget. -/
def glueGWF (wGp : List RndC → List C2 → Cell → FM C2) (rcP : List RndC) (oc : TailOutC)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) : FM C2 :=
  let y := rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  lift (g2Zero oc.lam) >>= fun z ↦ lift (g2Const 1 z) >>= fun one ↦
  lift (prodFG z one (eqFac z one oc.z) oc.z.length y) >>= fun ev ↦
  lift (g2Mul oc.lam ev pv) >>= fun acc ↦
  lift (colsGW z one oc.lam y oc.z.length wss oc.lam acc)

theorem rep_glueGW {wGpF : List RndC → List C2 → Cell → FM C2} {wGp : List RndC → List C2 → Cell → BM C2}
    (hw : ∀ rcP y gate, Rep (wGpF rcP y gate) (wGp rcP y gate)) (rcP : List RndC) (oc : TailOutC)
    (wss : List (List C2)) (rc : List RndC) (τ : List C2) (gate : Cell) :
    Rep (glueGWF wGpF rcP oc wss rc τ gate) (glueGW wGp rcP oc wss rc τ gate) :=
  rep_bind (hw _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_lift _

/-- **`finGen`'s twin**, over twins of its four gadget arguments. -/
def finGenF {kq : ℕ} (nf t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → FM (List Cell))
    (fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → FM (List C2))
    (fpG : List C2 → List Cell → Cell → FM (List C2)) (wG : List RndC → List C2 → Cell → FM C2)
    (_g _gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) : FM FinOutC :=
  let rc := roundsCells ℓ a
  let sc := (List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao := finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (openRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  lift (chkEqsG fs es gate) >>= fun _ ↦
  lift (foldsCG σc rc) >>= fun σf ↦
  lift (sc2 κ (ao + t * openStride lev) σf) >>= fun sr ↦
  lift (g2Zero σc) >>= fun z ↦
  lift (Lvm6.QC.mleG z κ sc sr.1) >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  lift (g2Mul wv mv sr.2) >>= fun e ↦
  lift (g2Assert e gate) >>= fun _ ↦
  pure ⟨rc, sc, ps, sr.1⟩

theorem rep_finGen {kq : ℕ} (nf t : ℕ) {posGF : (Fin (kq + 1) → C2) → Cell → FM (List Cell)}
    {posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell)}
    {fvGF : List RndC → List Cell → List (List (Option ℕ)) → Cell → FM (List C2)}
    {fvG : List RndC → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)}
    {fpGF : List C2 → List Cell → Cell → FM (List C2)} {fpG : List C2 → List Cell → Cell → BM (List C2)}
    {wGF : List RndC → List C2 → Cell → FM C2} {wG : List RndC → List C2 → Cell → BM C2}
    (hpos : ∀ ds gate, Rep (posGF ds gate) (posG ds gate))
    (hfv : ∀ rc ps rows gate, Rep (fvGF rc ps rows gate) (fvG rc ps rows gate))
    (hfp : ∀ sc ps gate, Rep (fpGF sc ps gate) (fpG sc ps gate))
    (hw : ∀ rc y gate, Rep (wGF rc y gate) (wG rc y gate))
    (g gT κ ℓ : ℕ) (lev : Level) (wdI a : ℕ) (σc : C2) (gate : Cell) :
    Rep (finGenF nf t posGF fvGF fpGF wGF g gT κ ℓ lev wdI a σc gate)
      (finGen nf t posG fvG fpG wG g gT κ ℓ lev wdI a σc gate) :=
  rep_bind (hpos _ _) fun _ ↦ rep_bind (hfv _ _ _ _) fun _ ↦ rep_bind (hfp _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (hw _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_pure _

/-! ## The node families (`node6E`): one `lift` per part -/

section Node

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

/-- **`treeG6`'s twin** (`16:1` RMFE zero-midstate `D = 24, S = 1`). -/
def treeG6F (κ a : ℕ) (gate : Cell) : FM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (rep 24 (P18.layerTape κ)) q1
  lift (treeHeadG κ a) >>= fun hd ↦
  lift (layers6G κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate) >>= fun cl ↦
  lift (En.treeEndG κ q2 cl gate) >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩

theorem rep_treeG6 (κ a : ℕ) (gate : Cell) : Rep (treeG6F κ a gate) (treeG6 κ a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_pure _

/-- **`spG6Multi`'s twin.** -/
def spG6MultiF (h a : ℕ) (gate : Cell) : FM SpOutC :=
  let q1 := layEnd (spHeadItemsMulti h) a
  let q2 := layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  lift (spHeadGMulti h a) >>= fun hd ↦
  lift (layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate) >>= fun cl ↦
  lift (spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate) >>= fun om ↦
  lift (En.spEndMultiG h (layEnd midItemsMulti q2) cl gate) >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩

theorem rep_spG6Multi (h a : ℕ) (gate : Cell) : Rep (spG6MultiF h a gate) (spG6Multi h a gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

/-- **`node6E`'s twin.** -/
def node6EF (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : FM NodeOutE :=
  treeG6F 18 aTree gate >>= fun t ↦ spG6MultiF 12 aSp gate >>= fun s ↦
    lift (ksLinkG6 12 10 3021 3471 3936 aLink gate) >>= fun l ↦
      lift (Lvm6.QD.ty6 Ti pubC ain yIn own ownY aTy gate) >>= fun y ↦ pure ⟨t, s, l, y⟩

theorem rep_node6E (Ti : Lvm6.Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2) (gate : Cell) :
    Rep (node6EF Ti pubC ain yIn own ownY gate) (node6E Ti pubC ain yIn own ownY gate) :=
  rep_bind (rep_treeG6 _ _ _) fun _ ↦ rep_bind (rep_spG6Multi _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_pure _

end Node

/-! ## CC and the families -/

/-- The fast builder for the three-level recursive check. -/
def ccGIF (I : Inp) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ringPhaseGen P17.gRing I.svT I.svS I.vs I.aRing gate) >>= fun rp ↦
  levCallF I B 0 gate >>= fun l0 ↦ levCallF I B 1 gate >>= fun l1 ↦
  lift (claimGlueG rp.val l0.1 l0.2.1) >>= fun s1 ↦ lift (claimGlueG s1 l1.1 l1.2.1) >>= fun s2 ↦
  let w0 := wBatchGF (claimGs I rp) rp.lam
  let w2 := glueGWF (glueGWF w0 l0.1 l0.2.1 l0.2.2) l1.1 l1.2.1 l1.2.2
  let lev := P17.lvl 2
  finGenF P17.finalLen lev.nOpen (posGenF (bOf B 2) lev.ht 7 4 lev.nOpen)
    (fun rc ↦ fvGenF lev.ht lev.fold P17.tail rc)
    fpGenHorner10F w2 lev.gFold 2 P17.tail lev.fold lev 32
    (I.aL 2) s2 gate >>= fun _ ↦ pure ()

theorem rep_ccGI (I : Inp) (B : ℕ) (gate : Cell) : Rep (ccGIF I B gate) (ccGI I B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦ rep_bind (rep_levCall _ _ _ _) fun _ ↦
    rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦
    rep_bind (rep_finGen _ _ (fun _ _ ↦ rep_posGen _ _ _ _ _ _ _) (fun _ _ _ _ ↦ rep_fvGen _ _ _ _ _ _ _)
      (fun _ _ _ ↦ rep_fpGenHorner10 _ _ _)
      (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_glueGW (fun _ _ _ ↦ rep_wBatchG _ _ _ _ _) _ _ _ _ _ _)
        _ _ _ _ _ _)
      _ _ _ _ _ _ _ _ _) fun _ ↦ rep_pure _

/-- **`ccGo`'s twin.** -/
def ccGoF (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) : FM Unit :=
  lift (ccPre o) >>= fun pr ↦ ccGIF (inpReal o lay pr.1 pr.2.1 pr.2.2) B gate

theorem rep_ccGo (o : NodeOutE) (lay : Lay) (B : ℕ) (gate : Cell) :
    Rep (ccGoF o lay B gate) (ccGo o lay B gate) :=
  rep_bind (rep_lift _) fun _ ↦ rep_ccGI _ _ _

/-- **`famQ6`'s twin.** -/
def famQ6F (lay : Lay) : FM Unit :=
  node6EF (tiOf lay) (pubCOf lay) ainC yInC ownC ownYC gateC >>= fun o ↦ lift famR >>= fun _ ↦
    ccGoF o lay ccbC gateC

theorem rep_famQ6 (lay : Lay) : Rep (famQ6F lay) (famQ6 lay) :=
  rep_bind (rep_node6E _ _ _ _ _ _ _) fun _ ↦ rep_bind (rep_lift _) fun _ ↦ rep_ccGo _ _ _ _

/-- **The deployed program, built fast.** -/
def progQ6F (lay : Lay) : Program := toProgramB nK 0 (famQ6F lay)

/-- **It is the deployed program**, for every layout. -/
theorem progQ6F_eq (lay : Lay) : progQ6F lay = progQ6 lay :=
  toProgramB_eq (rep_famQ6 lay) nK 0

/-- Alias kept for compatibility. -/
def progQ6Q (lay : Lay) : Program := progQ6F lay

theorem progQ6Q_eq (lay : Lay) : progQ6Q lay = progQ6 lay := progQ6F_eq lay

end Lvm6.BF
