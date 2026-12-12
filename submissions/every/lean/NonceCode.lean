import ShortFrontRecoverSlot
import NonceCodeDef

/-!
# Escape-coded fields of the compact front

Each nonce field of the compact front (and two constant words) is stored as a three-tier escape
code in one bit stream: `t1` bits `f1`; if `f1 = 2^t1 - 1`, then `t2` bits `f2`; if also
`f2 = 2^t2 - 1`, then `t3` bits `f3`. The value is `f1 + f2 + f3` over the tiers present.

The verifier and the extractor decode the stream with the same function `decodeAll`, written in
the machine's own word operations. The extractor runs one straight-line `decodeSlot` per field,
with the bit pointer in `rP`. Stream words are addressed by `(p >>> 6) &&& 1023`, so every read
stays in a fixed window of 1025 tape words whatever the stream holds.
-/

set_option maxRecDepth 4000

namespace NonceCode
open RecursionFast Lvm.X ShortFrontAligned

/-! ## The machine code -/

abbrev rP : Nat := rDensePos
abbrev rT : Nat := rDenseTmp
abbrev rX : Nat := rDenseAux
/-- Two more scratch registers; nothing reads them across the front's restoration. -/
def rY : Nat := 215
def rZ : Nat := 216

/-- Decode the field at bit pointer `rP` of the stream at tape word `base` into `rA`, and
advance `rP` by its length. -/
def decodeIR (base : Nat) (sp : Spec) : XIR :=
  .seq (.blk [.const rT 6, .op .shr rA rP rT, .const rT 1023, .op .and rA rA rT,
      .const rT (toWord base), .op .add rA rA rT])
    (.seq (.input rE rA)
      (.seq (.blk [.const rT 1, .op .add rA rA rT])
        (.seq (.input rX rA)
          (.blk [.const rT 63, .op .and rA rP rT, .op .shr rE rE rA,
            .const rT 1, .op .shl rX rX rT, .const rT 63, .op .sub rT rT rA, .op .shl rX rX rT,
            .op .add rE rE rX,
            .const rT (ones sp.t1), .op .and rA rE rT, .op .eq rX rA rT,
            .const rT (toWord sp.t1), .op .shr rE rE rT, .op .mul rE rE rX,
            .const rT (ones sp.t2), .op .and rY rE rT, .op .add rA rA rY, .op .eq rY rY rT,
            .op .mul rY rY rX,
            .const rT (toWord sp.t2), .op .shr rE rE rT, .op .mul rE rE rY,
            .const rT (ones sp.t3), .op .and rE rE rT, .op .add rA rA rE,
            .const rT (toWord sp.t2), .op .mul rZ rX rT, .const rT (toWord sp.t1),
            .op .add rZ rZ rT, .const rT (toWord sp.t3), .op .mul rX rY rT, .op .add rZ rZ rX,
            .op .add rP rP rZ]))))

/-- Decode one field and store it at dense word `j`. -/
def decodeSlot (base : Nat) (sp : Spec) (j : Nat) : XIR :=
  .seq (decodeIR base sp) (.seq (.blk [.const rZ (toWord (denseBase + j))]) (.store rZ rA))

/-- Decode the fields `xs` (spec, dense word) in order. -/
def decodeList (base : Nat) : List (Spec × Nat) → XIR
  | [] => .blk []
  | x :: xs => .seq (decodeSlot base x.1 x.2) (decodeList base xs)

/-- Start at bit 0 and decode. -/
def decodeFront (base : Nat) (xs : List (Spec × Nat)) : XIR :=
  .seq (.blk [.const rP 0]) (decodeList base xs)

theorem decodeIR_wf (base : Nat) (sp : Spec) : WF (decodeIR base sp) := by
  simp +decide [decodeIR, WF, Prim.dst, rA, rE, rDensePos, rDenseTmp, rDenseAux, rY, rZ]

theorem decodeIR_lo (base : Nat) (sp : Spec) : LoK (decodeIR base sp) := by
  simp +decide [decodeIR, LoK, Prim.dst, rA, rE, rDensePos, rDenseTmp, rDenseAux, regs, rY, rZ]

theorem decodeSlot_wf (base : Nat) (sp : Spec) (j : Nat) : WF (decodeSlot base sp j) :=
  ⟨decodeIR_wf base sp, by simp +decide [WF, Prim.dst, rZ, cTmp]⟩

theorem decodeList_wf (base : Nat) : ∀ xs : List (Spec × Nat), WF (decodeList base xs)
  | [] => by simp [decodeList, WF]
  | x :: xs => ⟨decodeSlot_wf base x.1 x.2, decodeList_wf base xs⟩

theorem decodeFront_wf (base : Nat) (xs : List (Spec × Nat)) : WF (decodeFront base xs) :=
  ⟨by simp +decide [WF, Prim.dst, rDensePos], decodeList_wf base xs⟩

/-- What `decodeIR` computes. -/
theorem decodeIR_reads (I : Array Word) (s : St) (inv : Inv s.M) (base : Nat) (sp : Spec) :
    let p := Lvm.X.rd s.M rP
    let w := windowAt (fun t => I.getD t 0) base p
    let after := (semXIR I (decodeIR base sp) s).M
    Lvm.X.rd after rA = value sp w ∧ Lvm.X.rd after rP = XOp.add.eval p (length sp w) := by
  have reg := inv.1
  change 256 ≤ s.M.size at reg
  simp only [decodeIR, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rDenseTmp, rDenseAux, rDensePos, rE, rA, rY, rZ]; omega)) only
    [rd_set_self, rd_set_ne, windowAt, wordIx, window, value, length, f1, e1, g1, f2, e2, f3]
  all_goals constructor <;> trivial

/-- Storing `rA` at dense word `j` after any register-only program `read`. -/
theorem save_heap (I : Array Word) (s : St) (j : Nat) (read : XIR) (inv : Inv s.M)
    (readWf : WF read) (readLo : LoK read)
    (fit : denseBase + j < s.M.size) (big : denseBase + j < 2 ^ 64) :
    let pre := semXIR I read s
    let after := semXIR I (.seq read (.seq (.blk [.const rZ (toWord (denseBase + j))]) (.store rZ rA))) s
    Lvm.X.rd after.M rP = Lvm.X.rd pre.M rP ∧
      ∀ i, regs ≤ i → Lvm.X.rd after.M i = if i = denseBase + j then Lvm.X.rd pre.M rA else Lvm.X.rd s.M i := by
  intro pre after
  let addr := semXIR I (.blk [.const rZ (toWord (denseBase + j))]) pre
  have inv0 : Inv pre.M := inv_sem _ readWf inv
  have inv1 : Inv addr.M := inv_sem _ (by simp +decide [WF, Prim.dst, rZ]) inv0
  have zFit : rZ < pre.M.size := lt_of_lt_of_le (by decide) inv0.1
  have hz : Lvm.X.rd addr.M rZ = toWord (denseBase + j) := by
    simp [addr, semXIR, runPrims, Prim.run, rd_set_self zFit]
  have keep (r : Nat) (hr : rZ ≠ r) : Lvm.X.rd addr.M r = Lvm.X.rd pre.M r := by
    simp [addr, semXIR, runPrims, Prim.run, rd_set_ne hr]
  have lo : regs ≤ denseBase + j := by unfold denseBase regs; omega
  have hi : denseBase + j < addr.M.size := by simpa [addr, pre] using fit
  have store : ∀ i, i ≠ cTmp → Lvm.X.rd (storeM addr.M rZ rA) i =
      if i = denseBase + j then Lvm.X.rd addr.M rA else Lvm.X.rd addr.M i :=
    fun i hi' => rd_storeM inv1 hz lo big hi (by decide) (by decide) hi'
  have eq : ∀ i, Lvm.X.rd after.M i = Lvm.X.rd (storeM addr.M rZ rA) i := by
    intro i
    change Lvm.X.rd (semXIR I (.seq read (.seq (.blk [.const rZ (toWord (denseBase + j))]) (.store rZ rA))) s).M i = _
    rw [semXIR_seq, semXIR_seq]
    rfl
  refine ⟨?_, ?_⟩
  · rw [eq, store rP (by decide), if_neg (by unfold denseBase rP rDensePos; omega), keep rP (by decide)]
  · intro i heap
    have iTmp : i ≠ cTmp := by simp only [regs, cTmp] at *; omega
    rw [eq, store i iTmp, keep rA (by decide)]
    split
    · rfl
    · have h1 : Lvm.X.rd addr.M i = Lvm.X.rd pre.M i :=
        hframeK I (.blk [.const rZ (toWord (denseBase + j))]) pre
          (by simp +decide [LoK, Prim.dst, rZ, regs]) i heap
      rw [h1]
      exact hframeK I read s readLo i heap

theorem decodeSlot_reads (I : Array Word) (s : St) (inv : Inv s.M) (base : Nat) (sp : Spec)
    (j : Nat) (fit : denseBase + j < s.M.size) (big : denseBase + j < 2 ^ 64) :
    let p := Lvm.X.rd s.M rP
    let w := windowAt (fun t => I.getD t 0) base p
    let after := (semXIR I (decodeSlot base sp j) s).M
    Lvm.X.rd after rP = XOp.add.eval p (length sp w) ∧
      ∀ i, regs ≤ i → Lvm.X.rd after i = if i = denseBase + j then value sp w else Lvm.X.rd s.M i := by
  intro p w after
  obtain ⟨val, ptr⟩ := decodeIR_reads I s inv base sp
  obtain ⟨hP, hH⟩ := save_heap I s j (decodeIR base sp) inv (decodeIR_wf base sp) (decodeIR_lo base sp) fit big
  refine ⟨hP.trans ptr, fun i heap => ?_⟩
  exact (hH i heap).trans (by rw [val])

/-- **The decoder's effect**: dense word `j` of the `i`-th field holds the `i`-th decoded value,
and no other heap cell changes. -/
theorem decodeList_sem (I : Array Word) (base : Nat) :
    ∀ (xs : List (Spec × Nat)) (s : St), Inv s.M →
      (∀ e ∈ xs, denseBase + e.2 < s.M.size ∧ denseBase + e.2 < 2 ^ 64) →
      (xs.map Prod.snd).Nodup →
      (∀ i (hi : i < xs.length), Lvm.X.rd (semXIR I (decodeList base xs) s).M (denseBase + xs[i].2) =
          (decodeAll (fun t => I.getD t 0) base (xs.map Prod.fst) (Lvm.X.rd s.M rP)).getD i 0) ∧
      (∀ k, regs ≤ k → (∀ e ∈ xs, k ≠ denseBase + e.2) →
          Lvm.X.rd (semXIR I (decodeList base xs) s).M k = Lvm.X.rd s.M k)
  | [], s, _, _, _ => ⟨fun i hi => absurd hi (by simp), fun _ _ _ => rfl⟩
  | x :: xs, s, inv, fit, nd => by
    obtain ⟨xf, xb⟩ := fit x (by simp)
    obtain ⟨ptr, heap⟩ := decodeSlot_reads I s inv base x.1 x.2 xf xb
    let next := semXIR I (decodeSlot base x.1 x.2) s
    have inv' : Inv next.M := inv_sem I (decodeSlot_wf ..) inv
    have fit' : ∀ e ∈ xs, denseBase + e.2 < next.M.size ∧ denseBase + e.2 < 2 ^ 64 := by
      intro e he
      simpa only [next, size_sem] using fit e (List.mem_cons_of_mem _ he)
    have distinct : x.2 ∉ xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using nd
    obtain ⟨hits, others⟩ := decodeList_sem I base xs next inv' fit' distinct.2
    have run : semXIR I (decodeList base (x :: xs)) s = semXIR I (decodeList base xs) next := rfl
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [run]
      cases i with
      | zero =>
        have loc : regs ≤ denseBase + x.2 := by unfold regs denseBase; omega
        have sep : ∀ e ∈ xs, denseBase + x.2 ≠ denseBase + e.2 := by
          intro e he same
          exact distinct.1 (List.mem_map.mpr ⟨e, he, by omega⟩)
        simp only [List.getElem_cons_zero]
        rw [others _ loc sep, heap _ loc, if_pos rfl]
        simp [decodeAll]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [hits i (by simpa using hi), ptr]
        simp [decodeAll]
    · intro k hk away
      rw [run, others k hk (fun e he => away e (List.mem_cons_of_mem _ he)),
        heap k hk, if_neg (away x (by simp))]

theorem decodeFront_sem (I : Array Word) (base : Nat) (xs : List (Spec × Nat)) (s : St)
    (inv : Inv s.M) (fit : ∀ e ∈ xs, denseBase + e.2 < s.M.size ∧ denseBase + e.2 < 2 ^ 64)
    (nd : (xs.map Prod.snd).Nodup) :
    (∀ i (hi : i < xs.length), Lvm.X.rd (semXIR I (decodeFront base xs) s).M (denseBase + xs[i].2) =
        (decodeAll (fun t => I.getD t 0) base (xs.map Prod.fst) 0).getD i 0) ∧
    (∀ k, regs ≤ k → (∀ e ∈ xs, k ≠ denseBase + e.2) →
        Lvm.X.rd (semXIR I (decodeFront base xs) s).M k = Lvm.X.rd s.M k) := by
  let start := semXIR I (.blk [.const rP 0]) s
  have inv0 : Inv start.M := inv_sem I (by simp +decide [WF, Prim.dst, rDensePos]) inv
  have pFit : rP < s.M.size := lt_of_lt_of_le (by decide) inv.1
  have zero : Lvm.X.rd start.M rP = 0 := by
    simp [start, semXIR, runPrims, Prim.run, rd_set_self pFit]
  have fit0 : ∀ e ∈ xs, denseBase + e.2 < start.M.size ∧ denseBase + e.2 < 2 ^ 64 := by
    intro e he; simpa only [start, size_sem] using fit e he
  obtain ⟨hits, others⟩ := decodeList_sem I base xs start inv0 fit0 nd
  have run : semXIR I (decodeFront base xs) s = semXIR I (decodeList base xs) start := rfl
  refine ⟨fun i hi => by rw [run, hits i hi, zero], fun k hk away => ?_⟩
  rw [run, others k hk away]
  exact hframeK I (.blk [.const rP 0]) s (by simp +decide [LoK, Prim.dst, rDensePos, regs]) k hk

/-! ## Resources -/

theorem decodeSlot_noLoop (base : Nat) (sp : Spec) (j : Nat) : NoLoopT (decodeSlot base sp j) := by
  simp [decodeSlot, decodeIR, NoLoopT]

theorem decodeList_noLoop (base : Nat) : ∀ xs : List (Spec × Nat), NoLoopT (decodeList base xs)
  | [] => trivial
  | x :: xs => ⟨decodeSlot_noLoop base x.1 x.2, decodeList_noLoop base xs⟩

theorem decodeFront_noLoop (base : Nat) (xs : List (Spec × Nat)) : NoLoopT (decodeFront base xs) :=
  ⟨trivial, decodeList_noLoop base xs⟩

theorem decodeSlot_cost (base : Nat) (sp : Spec) (j t : Nat) : cost (decodeSlot base sp j) t ≤ 100 := by
  simp [decodeSlot, decodeIR, cost, blkSteps]

theorem decodeList_cost (base t : Nat) : ∀ xs : List (Spec × Nat),
    cost (decodeList base xs) t ≤ 101 * xs.length + 1
  | [] => by simp [decodeList, cost, blkSteps]
  | x :: xs => by
    have a := decodeSlot_cost base x.1 x.2 t
    have b := decodeList_cost base t xs
    change cost (decodeSlot base x.1 x.2) t + cost (decodeList base xs) t + 1 ≤ _
    simp only [List.length_cons]
    omega

theorem decodeFront_cost (base t : Nat) (xs : List (Spec × Nat)) :
    cost (decodeFront base xs) t ≤ 101 * xs.length + 3 := by
  have a := decodeList_cost base t xs
  change blkSteps 1 + cost (decodeList base xs) t + 1 ≤ _
  have h1 : blkSteps 1 = 1 := rfl
  omega

theorem decodeSlot_size (base : Nat) (sp : Spec) (j : Nat) : sizeIR (decodeSlot base sp j) ≤ 100 := by
  simp [decodeSlot, decodeIR, sizeIR, blkSteps]

theorem decodeList_size (base : Nat) : ∀ xs : List (Spec × Nat),
    sizeIR (decodeList base xs) ≤ 101 * xs.length + 1
  | [] => by simp [decodeList, sizeIR, blkSteps]
  | x :: xs => by
    have a := decodeSlot_size base x.1 x.2
    have b := decodeList_size base xs
    change sizeIR (decodeSlot base x.1 x.2) + sizeIR (decodeList base xs) + 1 ≤ _
    simp only [List.length_cons]
    omega

theorem decodeFront_size (base : Nat) (xs : List (Spec × Nat)) :
    sizeIR (decodeFront base xs) ≤ 101 * xs.length + 3 := by
  have a := decodeList_size base xs
  change blkSteps 1 + sizeIR (decodeList base xs) + 1 ≤ _
  have h1 : blkSteps 1 = 1 := rfl
  omega

end NonceCode
