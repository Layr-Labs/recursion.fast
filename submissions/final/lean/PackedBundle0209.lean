import PackedBundle0205
import PackedBundle0204
import Lvm6VHdr
import PackedBundle0200
import PackedBundle0187Part1
import PackedBundle0134Part2
import PackedBundle0208
import PackedBundle0116

section ScopeLvm6QKMid
-- New for lvm6 (WP CB). The middle-state opening of a Keccak batch in the node circuit (FORMAT6 §6.2
-- row 9, §6.3): 6 plain rounds over the slot bits, `c_out`, and the check `midWt·c_out = final`,
-- with its HAR (gated assertion).


/-!
# The middle-state opening (generator and HAR)

* **`midProg base rseg rlane cst`**: row 9 of `kHead6` (`base = 8` for the tree, `25` for the
  sponge): `sumcheckE2 gC2 cst 3` over 6 slot bits, `E(1)` = `c_out`, `require (midWt …·c_out =
  final)`.
* **`treeMidG base q cst seg lanes gate`**: the gadget. `sc2 6` from lane `q`, `c_out` at `q + 84`,
  the `eq` table of the slot point (126 products), `Σ_{ℓ<25} eq(ϱ, base+ℓ)·eq(r_lane, ℓ)` from the
  head's lane table (25), then `(1 + r_seg)·Σ·c_out + final` asserted zero under the gate.
* **`treeMid_har`**: with the lane table representing `eqKernelF r_lane`, the gadget re-executes
  `midProg` (its check included) and hands on the slot point and `c_out`.
-/

set_option autoImplicit false

namespace Lvm6.QK

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
open Finset

variable {c : Ctx} {M : Mem}

theorem hs_and {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩

theorem lsum_range' (f : ℕ → E2) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem ev2_getD {l : List C2} {L : List E2} (h : l.map (ev2 M) = L) {i : ℕ} (hi : i < L.length) :
    ev2 M (l.getD i default) = L.getD i 0 := by
  have hl : i < l.length := by rw [← h, List.length_map] at hi; exact hi
  rw [← h, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_map]

/-! ## Multi-segment (`D = 3, S = 8`, 8 slot bits) middle-state opening -/

/-- Multi-segment row 9: 8-round middle-state opening and check with `KB.midWtB`. -/
def midProgMulti (rseg rlane : List E2) (cst : E2) : VerifierProgram (List E2 × E2) :=
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦ e2Read >>= fun cout ↦
  VerifierProgram.require (Lvm6.KB.midWtB rseg rlane om.1 * cout = om.2) >>= fun _ ↦ pure (om.1, cout)

/-- Its items (`8` plain rounds + `c_out`). -/
def midItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 1]

theorem layEnd_rep8 (q : ℕ) : layEnd (rep 8 (rnd 2 2)) q = q + 112 := by
  simp only [rep, rnd, List.replicate, List.flatten, List.append_eq, List.cons_append,
    List.nil_append, List.append_nil, layEnd]

/-- **The multi-segment middle-state opening gadget** (`25 * (m + 1) + l`, `m < 7`). -/
def spMidGMulti (q : ℕ) (cst : C2) (rseg lanes : List C2) (gate : Cell) : BM (List C2 × C2) :=
  sc2 8 q cst >>= fun om ↦
  let cout := ld2 (q + 112)
  g2Zero cout >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] om.1 >>= fun tab ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 7) >>= fun ms ↦
  g2Dot z ((List.range 7).map fun m ↦ (segs.getD m default, ms.getD m default)) >>= fun w ↦
  g2Mul w cout om.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦ pure (om.1, cout)

theorem hsM_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) fun r ↦ ev2 M r = g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
    hs_bind (hsM_mapB f g l fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) fun rs hrs ↦
      hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

/-- **The multi-segment middle-state gadget re-executes `midProgMulti`**, its check included. -/
theorem spMidMulti_har (q : ℕ) (cst : C2) (rseg lanes : List C2) (rsegV rlane : List E2)
    (hrs : rsegV.length = 3) (hrseg : rseg.map (ev2 M) = rsegV)
    (hrl : rlane.length = 5) (hlan : lanes.map (ev2 M) = eqKernelF rlane)
    (gate : Cell) (hg : gate.val M = 1) :
    HsA c M (spMidGMulti q cst rseg lanes gate) fun o ↦
      Runs M (layItems midItemsMulti q) (midProgMulti rsegV rlane (ev2 M cst))
        (fun r ↦ r.1 = o.1.map (ev2 M) ∧ r.2 = ev2 M o.2) := by
  unfold spMidGMulti
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q cst) (hs_sc2 8 q cst)))
    fun om hh ↦ ?_
  obtain ⟨hom, homs, -⟩ := hh
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] om.1)) fun tab htab ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] rseg)) fun segs hsegs ↦ ?_
  rw [hz, add_zero] at hone
  have htab' := eqTab_ev2 hone _ htab
  have hsegs' := eqTab_ev2 hone _ hsegs
  rw [hrseg] at hsegs'
  have hms : Hs c M (mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 7))
      (fun ms ↦ ms.map (ev2 M) = (List.range 7).map fun m ↦
        ∑ l ∈ range 25, ev2 M (tab.getD (25 * (m + 1) + l) default) * ev2 M (lanes.getD l default)) :=
    hsM_mapB _ _ _ fun m _ ↦ hs_mono (hs_g2Dot z _) fun r hr ↦ by
      rw [ev2, hr, hz, zero_add, ev2_sum, List.map_map, List.map_map, ← lsum_range']
      congr 1
      exact List.map_congr_left fun l _ ↦ by simp [ev2, FE2.fe2_mul_eq]
  refine hsA_bind (hsA_of_hs hms) fun ms hms' ↦
    hsA_bind (hsA_of_hs (hs_g2Dot _ _)) fun w hw ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk : ev2 M w * ev2 M (ld2 (q + 112)) = ev2 M om.2 := by
    have h0 : w.val M * (ld2 (q + 112)).val M = om.2.val M := by
      rw [he] at hE
      linear_combination hE - om.2.val M * CharTwo.two_eq_zero (R := FE2)
    simp only [ev2, ← FE2.fe2_mul_eq, h0]
  have hlen : (om.1.map (ev2 M)).length = 8 := by
    rw [homs, List.map_map, List.length_map, sc2Ans_length]
  have hw' : ev2 M w = Lvm6.KB.midWtB rsegV rlane (om.1.map (ev2 M)) := by
    rw [ev2, hw, hz, zero_add, ev2_sum, List.map_map, List.map_map, lsum_range', Lvm6.KB.midWtB]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm' : m < 7 := mem_range.mp hm
    have h1 : ev2 M (segs.getD m default) = eqAtF rsegV m := by
      rw [ev2_getD hsegs' (by rw [eqKernelF_length, hrs]; norm_num; omega), eqKernelF_getD,
        if_pos (by rw [hrs]; norm_num; omega)]
    have h2 : ev2 M (ms.getD m default) =
        ∑ l ∈ range 25, eqAtF (om.1.map (ev2 M)) (25 * (m + 1) + l) * eqAtF rlane l := by
      rw [ev2_getD hms' (by simp [hm']), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hm']
      simp only [Option.map_some, Option.getD_some]
      refine sum_congr rfl fun l hl ↦ ?_
      have hl' : l < 25 := mem_range.mp hl
      rw [ev2_getD htab' (by rw [eqKernelF_length, hlen]; norm_num; omega),
        ev2_getD hlan (by rw [eqKernelF_length, hrl]; norm_num; omega),
        eqKernelF_getD, eqKernelF_getD, if_pos (by rw [hlen]; norm_num; omega),
        if_pos (by rw [hrl]; norm_num; omega)]
    simp only [Function.comp_apply, FE2.fe2_mul_eq]
    exact congrArg₂ (· * ·) h1 h2
  intro hpw evs hev
  rw [show layItems midItemsMulti q = layItems (rep 8 (rnd 2 2)) q ++ (layItems [.E 1] (q + 112) ++ []) by
    rw [midItemsMulti, layItems_append, layEnd_rep8, List.append_nil]] at hpw hev
  refine runs_bind (hom) (fun omv homv ↦ runs_bind (runs_e2Read' M (q + 112)) fun cout hcout ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨homv.1, hcout⟩)
    hpw evs hev
  rw [homv.1, homv.2, hcout, ← hw', hchk]

end Lvm6.QK

end ScopeLvm6QKMid

section ScopeLvm6NodeChild
-- New for lvm6 (WP NODE). The child side of `node6`: CA3's two open items (the reassembled proof's header
-- check and magic), the child accepted by `VSasm` from `ChildOk`, and `node6V` from the child and `σ_leaf`.




/-!
# The child accepted, and `node6V` from the child

* **`hdrOk_of_childHdr6 : Stmt.hdrOk_of_childHdr6`**, **`isS_of_childHdr6 : Stmt.isS_of_childHdr6`** (CA3): the
  reassembled proof of a linked trace of `planOf P17` starts with the seed's `HDR` (`bl_reassemble`: entry 0
  carries nothing, entry 1 its `HDR`, 824 bytes), so `V_S`'s header check reads `ChildHdr6`'s bytes.
* **`accV_of_childOk`**: `ChildOk Φ vk c tr σ` gives `accV (VSasm Φ P17) vk c ⟨reassemble6 P6 tr, tr, σ⟩` (CA's
  `accV_of_link` with the static facts at `P17`: `simOK_P17`, `planOf_P17`, `cdConsts_P17`).
* **`node6V_of_child`**: if in node mode the tree relation and `rest` give `ChildOk` of the stack's child for
  `(x.vk, x.c')` and `σ_leaf` signing `traceDigest []` under `x.vk`, then `Stmt.node6V (VSasm Φ) rest`.
-/

set_option autoImplicit false

namespace Lvm6.Node

open RecursionFast Lvm.T Lvm6.Q Lvm.Replay
open RecursionFast.WitnessSending (encode)

/-! ## Bytes -/

theorem u64At_le8 (x : ByteArray) (o : ℕ) : Lvm.u64At x o = le8 (bl x) o := by
  show (Lvm.laneAt x o).toNat = _
  rw [Lvm.VEq.toNat_laneAt]
  simp only [le8, Fin.sum_univ_eight, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_append, List.sum_append, get!_bl]
  norm_num

theorem digestAt_dig32 (x : ByteArray) (o : ℕ) : Lvm.digestAt x o = dig32 (bl x) o := by
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, dig32, Vector.getElem_ofFn, get!_bl]

/-! ## The reassembled proof starts with `HDR` -/

theorem P6_eq : P6 = Lvm6.planP17 := Lvm6.planOf_P17_eq

theorem P6_get0 : P6.getD 0 default = ⟨.q0, 7⟩ := by
  rw [P6_eq]
  rfl

theorem P6_get1 : P6.getD 1 default = ⟨.fs 0 0, seedLen P17⟩ := by
  rw [P6_eq, seedLen_P17.1]
  rfl

theorem P6_two : 2 ≤ P6.length := cdConsts_P17.2.2.2.2.1

theorem hdrLen_P17 : hdrLen P17 = 824 := cdConsts_P17.2.1

theorem seed_size {c : Digest} {tr : Trace} (hL : LinkOk6 P6 c tr) : (qOf tr 1).size = 856 := by
  have h := (hL.2 1 (by rw [hL.1]; exact P6_two)).1
  rw [h]
  exact cdConsts_P17.2.2.2.1

theorem hdrOf6_length {c : Digest} {tr : Trace} (hL : LinkOk6 P6 c tr) : (hdrOf6 tr).length = 824 := by
  rw [hdrOf6, List.length_drop, Lvm6.Q.bl_size, seed_size hL]

theorem bodyTo_succ (tr : Trace) (P : List PE6) (k : ℕ) :
    bodyTo tr P (k + 1) = bodyTo tr P k ++ contrib6 tr k (P.getD k default) := by
  simp [bodyTo, List.range_succ]

theorem bodyTo_P6_two (tr : Trace) : bodyTo tr P6 2 = hdrOf6 tr := by
  rw [bodyTo_succ, bodyTo_succ, P6_get0, P6_get1]
  simp [bodyTo, contrib6, hdrOf6]

theorem bodyTo_P6_from (tr : Trace) : ∀ j, ∃ rest, bodyTo tr P6 (j + 2) = hdrOf6 tr ++ rest
  | 0 => ⟨[], by rw [bodyTo_P6_two, List.append_nil]⟩
  | j + 1 => by
    obtain ⟨r, hr⟩ := bodyTo_P6_from tr j
    exact ⟨r ++ _, by rw [show j + 1 + 2 = (j + 2) + 1 by omega, bodyTo_succ, hr, List.append_assoc]⟩

/-- **The reassembled proof is `HDR ‖ BODY`**: its bytes start with the seed's `HDR`. -/
theorem bl_reassemble (tr : Trace) : ∃ rest, bl (reassemble6 P6 tr) = hdrOf6 tr ++ rest := by
  rw [reassemble6, bl_mk]
  have h := bodyTo_P6_from tr (P6.length - 2)
  rwa [show P6.length - 2 + 2 = P6.length by have := P6_two; omega] at h

theorem extract_hdr {c : Digest} {tr : Trace} (hL : LinkOk6 P6 c tr) :
    bl ((reassemble6 P6 tr).extract 0 (hdrLen P17)) = hdrOf6 tr := by
  obtain ⟨rest, h⟩ := bl_reassemble tr
  rw [show hdrLen P17 = 0 + (hdrOf6 tr).length by rw [hdrOf6_length hL, hdrLen_P17]]
  exact Lvm6.Q.bl_extract_body (by rw [List.drop_zero, h]) rfl

theorem magic_getD {H : List UInt8} (hm : H.take 8 = magic6) {i : ℕ} (hi : i < 8) :
    H.getD i 0 = magic6.getD i 0 := by
  rw [← hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]

/-- **CA3 open item 1.** -/
theorem hdrOk_of_childHdr6 : Stmt.hdrOk_of_childHdr6 := by
  intro vk c tr hL hH
  have hbl := extract_hdr hL
  simp only [ChildHdr6] at hH
  obtain ⟨hm, hb, hn, hz, hv, hc⟩ := hH
  generalize (reassemble6 P6 tr).extract 0 (hdrLen P17) = x at hbl ⊢
  have hlog : (2 : ℕ) ^ P17.logN = 2 ^ 17 := rfl
  have e1 : ((List.range 8).all fun i => x.get! i == V.magic6.getD i 0) = true := by
    refine List.all_eq_true.mpr fun i hi => ?_
    have hi8 := List.mem_range.mp hi
    rw [get!_bl, hbl, beq_iff_eq, magic_getD hm hi8]
    rfl
  have e2 : decide (Lvm.digestAt x 88 = vk) = true := by
    rw [digestAt_dig32, hbl]; exact decide_eq_true hv
  have e3 : (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) = true := by
    rw [u64At_le8, hbl]; rcases hb with h | h <;> simp [h]
  have e4 : (Lvm.u64At x 16 == 2 ^ P17.logN) = true := by
    rw [u64At_le8, hbl, hn, hlog]; exact beq_self_eq_true _
  have e5 : (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) = true := by
    rw [u64At_le8, digestAt_dig32, hbl]
    by_cases h0 : le8 (hdrOf6 tr) 8 = 0
    · simp [h0, hz h0]
    · simp [h0]
  have e6 : decide (c = V.stmtWith leafStmtF nodeStmtF x) = true := by
    rw [V.stmtWith, u64At_le8, u64At_le8, digestAt_dig32, digestAt_dig32, hbl, leafStmtF_eq, nodeStmtF_eq]
    exact decide_eq_true hc
  simp only [V.hdrOkWith, e1, e2, e3, e4, e5, e6, Bool.and_self]

theorem data_getD (π : ByteArray) : π.data.getD 0 0 = (bl π).getD 0 0 := by
  first
    | simp [bl, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
    | simp [bl, Array.getD, List.getD_eq_getElem?_getD]

/-- **CA3 open item 2.** -/
theorem isS_of_childHdr6 : Stmt.isS_of_childHdr6 := by
  intro vk c tr hL hH
  obtain ⟨rest, h⟩ := bl_reassemble tr
  have h0 : (bl (reassemble6 P6 tr)).getD 0 0 = 0x53 := by
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdrOf6_length hL]; omega),
      ← List.getD_eq_getElem?_getD, magic_getD hH.1 (by omega)]
    rfl
  unfold isS
  rw [data_getD, h0]
  rfl

/-! ## The child accepted -/

theorem contrib6_length (tr : Trace) (i : ℕ) (e : PE6) : (contrib6 tr i e).length ≤ (qOf tr i).size := by
  have hb : (bl (qOf tr i)).length = (qOf tr i).size := by rw [bl, Array.length_toList]; rfl
  unfold contrib6
  split
  · simp
  · simp [hb]
  · simp [hb]
  · simp [hb]
  · split_ifs <;> simp [hb]

theorem qOf_size_le {c : Digest} {tr : Trace} (hL : LinkOk6 P6 c tr) (hcap : ∀ e ∈ P6, e.len ≤ queryCap)
    (i : ℕ) : (qOf tr i).size ≤ queryCap := by
  by_cases hi : i < tr.length
  · have hq : qOf tr i = tr[i].1 := by
      simp only [qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hq]
    exact size_of_link hL hcap _ (List.getElem_mem hi)
  · rw [qOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show tr.length ≤ i by omega)]
    exact Nat.zero_le _

theorem size_mk (l : List UInt8) : (⟨l.toArray⟩ : ByteArray).size = l.length := by
  simp [ByteArray.size]

theorem sum_const_range (n c : ℕ) : ((List.range n).map fun _ => c).sum = n * c := by
  simp

theorem reassemble6_size {c : Digest} {tr : Trace} (hL : LinkOk6 P6 c tr) (hcap : ∀ e ∈ P6, e.len ≤ queryCap)
    (hn : P6.length ≤ 16384) : (reassemble6 P6 tr).size < 2 ^ 64 := by
  have hs : (reassemble6 P6 tr).size = (bodyTo tr P6 P6.length).length := size_mk _
  have hle : (bodyTo tr P6 P6.length).length ≤ P6.length * queryCap := by
    rw [bodyTo, List.length_flatMap]
    calc ((List.range P6.length).map fun i => (contrib6 tr i (P6.getD i default)).length).sum
        ≤ ((List.range P6.length).map fun _ => queryCap).sum :=
          List.sum_le_sum fun i _ => (contrib6_length tr i _).trans (qOf_size_le hL hcap i)
      _ = P6.length * queryCap := sum_const_range _ _
  rw [hs]
  calc _ ≤ P6.length * queryCap := hle
    _ ≤ 16384 * queryCap := Nat.mul_le_mul_right _ hn
    _ < 2 ^ 64 := by simp [queryCap]

theorem P6_len_le : P6.length ≤ 16384 := by
  rw [planOf_P17.2.2.1, qS_P17]
  decide

theorem P6_cap : ∀ e ∈ P6, e.len ≤ queryCap := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp planOf_P17.2.2.2.2 e he)

/-- `accV` of an `'S'` proof reads `VS` at the key only. -/
theorem accV_S {VS VS' : SProg} {vk c : Digest} {p : Signed} (hS : isS p.π = true)
    (h : VS vk c p.π = VS' vk c p.π) : accV VS vk c p = accV VS' vk c p := by
  simp only [accV]
  rw [V_S VS vk c p.π hS, V_S VS' vk c p.π hS, h]

/-- **The child is accepted** by `VSasm Φ P17`. -/
theorem accV_of_childOk {Φ : Phases} {vk c : Digest} {tr : Trace} {σ : Sig} (h : ChildOk Φ vk c tr σ) :
    accV (VSasm Φ P17) vk c ⟨reassemble6 P6 tr, tr, σ⟩ = true := by
  have hS := isS_of_childHdr6 vk c tr h.link h.hdr
  rw [accV_S (VS' := V.VS6 (Lvm6.toV P17) (F6 Φ P17 vk)) (p := ⟨reassemble6 P6 tr, tr, σ⟩) hS
    (by unfold VSasm; rfl)]
  exact accV_of_link P17 simOK_P17 planOf_P17.2.1 hS h.link (hdrOk_of_childHdr6 vk c tr h.link h.hdr) h.pow
    h.dec (P6_len_le.trans (by decide)) P6_cap (reassemble6_size h.link P6_cap P6_len_le) h.sig

/-! ## `node6V` from the child -/

/-- The child a stack carries: the reassembled proof of the decoded trace `trOf q`, with `σ'`. -/
def childOf6 (trOf : Stack → Trace) (σOf : Stack → Sig) (q : Stack) : Signed :=
  ⟨reassemble6 P6 (trOf q), trOf q, σOf q⟩

/-- **`node6V` from the child and `σ_leaf`**. -/
theorem node6V_of_child (Φ : Phases) (rest : Hdr → Stack → Prop) (trOf : Stack → Trace)
    (σOf σlOf : Stack → Sig)
    (h : ∀ x q, x.b = 1 → TreeOk q x.h → rest x q →
      ChildOk Φ x.vk x.c' (trOf q) (σOf q) ∧ SigOk x.vk (traceDigest []) (σlOf q) = true) :
    Stmt.node6V (VSasm Φ) rest (childOf6 trOf σOf) σlOf := by
  intro vk c x q hwf hok hvk hg
  rcases hwf.b_le with hb | hb
  · exact node6_leaf (VSasm Φ P17) vk rest _ _ hwf hok hb hg
  obtain ⟨hch, hsl⟩ := h x q hb hg.1 hg.2
  subst hvk
  have hc : c = stmtOf x := of_decide_eq_true hok
  have hb0 : x.b ≠ 0 := by rw [hb]; decide
  rw [witOf6, if_neg hb0]
  have hR : Rel (accV (VSasm Φ P17) x.vk) (leafStmt x.h x.n.toNat) (.leaf (blocksOf q)) := by
    refine ⟨by simp [length_blocksOfAt, leafCap], ?_⟩
    rw [length_blocksOfAt, treeOk_sound hg.1, hwf.n_eq]
    rfl
  refine ⟨?_, accV_of_childOk hch, ?_⟩
  · rw [hc, stmtOf, if_neg hb0, leafStmtF_eq, nodeStmtF_eq]
  · simp only [accV, accWith, Bool.and_eq_true, decide_eq_true_eq, SigOkF_eq, traceDigestF_eq]
    refine ⟨⟨⟨⟨?_, by simp⟩, by simp⟩, hsl⟩, ?_⟩
    · rw [WitnessSending.size_encode_leaf, length_blocksOfAt]
      norm_num
    · rw [V_encode _ hR]
      rfl

end Lvm6.Node

end ScopeLvm6NodeChild

section ScopeLvm6QCWhir
-- New for lvm6 (WP CC). Generators and HARs of the opening family's transcript part: a fold round,
-- a level's fold rounds, the level interface (with position and value gadgets as parameters), one
-- level, and the ring group (CC-1 … CC-5 of `Lvm6QCStmt`).


/-!
# The opening's rounds, interface, level and ring group (generator and HAR)

The transcript part of the opening asserts nothing: its values are stream lanes (`ld2`), its
grinds are `PowLayO` (CD's PoW rows), its positions and opened values come from the gadgets the
statements take (`posG`, `valsG`). So the generators place no rows of their own:

* `roundGen g a`: `u₀, w, c₀, c₁` at `a, a + 2, a + 4, a + 6`, `α` at `a + 9`, `β` at `a + 18`;
  **`roundHar : RoundHarStmt roundGen`**. `roundsGen`, **`roundsHar`** (27 lanes a round).
* `tailGen`: the high part from `a`, the OOD point's answers (`ansAt`), `y`, the positions from
  `posG` on the query group's first `kq + 1` answers, `λ` its answer `kq + 1`, the values from
  `valsG` on the opened rows (`openRows`); **`tailHar L : TailHarStmt L (tailGen …)`** via
  `runsO_tailP` (the `RunsO` fact for any cells meeting the gadgets' conclusions).
* `levelGen`, **`levelHar L : LevelHarStmt L (levelGen …)`**: rounds, then the interface at
  `a + 27ℓ`, whose value gadget reads the rounds' cells.
* `ringGen g a`: `f`, `g`, `λ₀` = answers `0–7`, `8–15`, `16` of the group; **`ringHar`**.
-/

set_option autoImplicit false

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)

theorem runsO_of_eq {β : Type} {M : Mem} {l l' : List OEv} {p : VerifierProgram β} {P : β → Prop}
    (hl : l' = l) (h : RunsO M l p P) : RunsO M l' p P := hl ▸ h

/-- Answers `s … s + m − 1` of a ground group are the lanes `ansAt`. -/
theorem ans_slice {M : Mem} {a k : ℕ} {v : List E}
    (hv : v.map e2OfE = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) (s m : ℕ) (hsm : s + m ≤ k + 1) :
    ((v.drop s).take m).map e2OfE = (List.range m).map fun j ↦ ev2 M (ansAt a (s + j)) := by
  have hlen : v.length = k + 1 := by
    have := congrArg List.length hv
    simpa [draws] using this
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, List.length_range, hlen]
    omega
  · intro j h1 h2
    have hj : s + j < v.length := by
      simp only [List.length_map, List.length_take, List.length_drop, hlen] at h1
      omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [← ground_ansE hv (j := s + j) (by omega), List.getD_eq_getElem _ _ hj]

/-! ## Fold rounds -/

/-- **A fold round's cells**: the four scalars, `α`, `β`. -/
def roundCells (a : ℕ) : RndC :=
  ⟨ld2 a, ld2 (a + 2), ld2 (a + 4), ld2 (a + 6), ld2 (a + 9), ld2 (a + 18)⟩

/-- **The fold round generator** (no rows). -/
def roundGen (_g a : ℕ) (_gate : Cell) : BM RndC := pure (roundCells a)

theorem runsO_roundP (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    RunsO M (layRound g a) (Whir.roundP Whir.chalE2 g) (RndRep M (roundCells a)) := by
  refine runsO_of_eq ?_ (runsO_bind (runsO_readF M a) fun u hu ↦ runsO_bind (runsO_readF M (a + 2))
    fun w hw ↦ runsO_bind (runsO_readF M (a + 4)) fun c0 hc0 ↦ runsO_bind (runsO_readF M (a + 6))
    fun c1 hc1 ↦ runsO_bind (runsO_ground M hg 1 (a + 8)) fun v hv ↦
      runsO_pure (P := RndRep M (roundCells a)) ?_)
  · simp [layRound, layItems, bl, List.range_succ]
  · have h0 := ground_ans hv (j := 0) (by omega)
    have h1 := ground_ans hv (j := 1) le_rfl
    simp only [ansAt] at h0 h1
    refine ⟨hu.symm, hw.symm, hc0.symm, hc1.symm, ?_, ?_⟩
    · exact h0.symm
    · exact h1.symm

/-- **CC-1 proved.** -/
theorem roundHar : RoundHarStmt roundGen := fun g hg a gate c M _ ↦
  hsA_pure (runsO_roundP M hg a)

/-- The cells of `ℓ` rounds from lane `a`, 27 lanes apart. -/
def roundsCells (ℓ a : ℕ) : List RndC := (List.range ℓ).map fun j ↦ roundCells (a + 27 * j)

/-- **`ℓ` fold rounds' generator** (no rows). -/
def roundsGen (_g ℓ a : ℕ) (_gate : Cell) : BM (List RndC) := pure (roundsCells ℓ a)

theorem roundsGen_eq (g ℓ a : ℕ) (gate : Cell) : roundsGen g ℓ a gate = pure (roundsCells ℓ a) := rfl

theorem runsO_roundsP (M : Mem) {g : ℕ} (hg : g ≤ 64) : ∀ (ℓ a : ℕ),
    RunsO M (layRounds g ℓ a) (Whir.roundsP Whir.chalE2 g ℓ) (RndsRep M (roundsCells ℓ a))
  | 0, a => runsO_pure List.Forall₂.nil
  | ℓ + 1, a => by
    have e : roundsCells (ℓ + 1) a = roundCells a :: roundsCells ℓ (a + 27) := by
      simp only [roundsCells, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; ring
    rw [e]
    exact runsO_of_eq (List.append_nil _ ▸ rfl) (runsO_bind (runsO_roundP M hg a) fun r hr ↦
      runsO_bind (runsO_roundsP M hg ℓ (a + 27)) fun rs hrs ↦
        runsO_pure (P := RndsRep M _) (List.Forall₂.cons hr hrs))

/-- **CC-2 proved.** -/
theorem roundsHar : RoundsHarStmt roundsGen := fun g hg ℓ a gate c M _ ↦ by
  rw [roundsGen_eq]
  exact hsA_pure (runsO_roundsP M hg ℓ a)

/-! ## The level interface -/

/-- **The level interface's cells**: the high part from `a`, the OOD point (answers of the group
whose nonce is at `a₂ + 9`), `y`, the positions (`posG` on the query group's first `kq + 1`
answers), `λ` (its answer `kq + 1`), the values (`valsG` on the opened rows). -/
def tailGen {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (lev : Level) (wdI lvN a : ℕ) (gate : Cell) : BM TailOutC :=
  let a2 := a + 2 * nh + 9 + 4 * 2 ^ lvN
  let aq := a2 + 9 + 10 + 9 * ko + 2 * 1
  let hi := (List.range nh).map fun j ↦ ld2 (a + 2 * j)
  posG (fun j ↦ ansAt aq j) gate >>= fun ps ↦
    valsG hi ps (openRows lev wdI (tailOpenAt nh ko kq lvN a - 4) t) gate >>= fun cs ↦
      pure ⟨hi, List.ofFn (fun j : Fin (ko + 1) ↦ ansAt (a2 + 9) j), ld2 (a2 + 9 + 10 + 9 * ko), ps,
        ansAt aq (kq + 1), cs⟩

theorem layTail_eq (nh ko kq t : ℕ) (lev : Level) (wdI ht wd lvN gO gQ a : ℕ) :
    layTail nh ko kq t lev wdI ht wd lvN gO gQ a =
      bl (layItems [.E nh] a) ++ ([.b (.d (a + 2 * nh) 0)] ++ ([.c ht wd] ++ ([.b (.d (a + 2 * nh + 9 + 4 * 2 ^ lvN) 0)] ++
        (bl (layItems [.G gO, .D ko] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9)) ++
        (bl (layItems [.E 1] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko)) ++
        (bl (layItems [.G gQ, .D (kq + 1)] (a + 2 * nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * ko + 2 * 1)) ++
        ([.o (openRows lev wdI (tailOpenAt nh ko kq lvN a - 4) t)] ++ []))))))) := by
  simp only [layTail, List.append_assoc, List.append_nil, List.cons_append]
  rw [show [Lvm6.V.Item.G gO, Lvm6.V.Item.D ko, Lvm6.V.Item.E 1, Lvm6.V.Item.G gQ, Lvm6.V.Item.D (kq + 1)] =
    [Lvm6.V.Item.G gO, Lvm6.V.Item.D ko] ++ ([Lvm6.V.Item.E 1] ++ [Lvm6.V.Item.G gQ, Lvm6.V.Item.D (kq + 1)]) from rfl,
    layItems_append, layItems_append]
  simp only [bl_append, List.append_assoc, layEnd]

variable {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m')

/-- **The interface runs** for any cells that meet the gadgets' conclusions. -/
theorem runsO_tailP (M : Mem) (vals : List E2 → (Fin L.t → Fin n) → List (List K) → Fin L.t → E2)
    {ht wd i gO gQ : ℕ} (hgO : gO ≤ 64) (hgQ : gQ ≤ 64) (lev : Level) (wdI lvN a : ℕ)
    (ps : List Cell) (cs : List C2)
    (hps : posOf M ps = List.ofFn fun k ↦ (L.pos (fun j ↦ ev2 M
      (ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) j)) k : ℕ))
    (hcs : ∀ p : Fin L.t → Fin n, posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
      cs.map (ev2 M) = List.ofFn (vals (((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M)) p
        (rowsOf M (openRows lev wdI (tailOpenAt L.nh L.ko L.kq lvN a - 4) L.t)))) :
    RunsO M (layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ a)
      (Whir.tailP L Whir.chalE2 ht wd i gO gQ vals)
      (TailRep M ⟨(List.range L.nh).map fun j ↦ ld2 (a + 2 * j),
        List.ofFn (fun j : Fin (L.ko + 1) ↦ ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9) j),
        ld2 (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko), ps,
        ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) (L.kq + 1), cs⟩) := by
  rw [layTail_eq]
  refine runsO_bind (runsO_readFs M L.nh a) fun hi hhi ↦ runsO_bind (runsO_sep M _)
    fun _ _ ↦ runsO_bind (runsO_commit M ht wd)
    fun _ _ ↦ runsO_bind (runsO_sep M _) fun _ _ ↦ runsO_bind (runsO_ground M hgO L.ko _)
    fun zv hzv ↦ runsO_bind (runsO_readF M _) fun y hy ↦ runsO_bind (runsO_ground M hgQ (L.kq + 1) _)
    fun qv hqv ↦ runsO_bind (runsO_query M i _ _) fun rows hrows ↦ runsO_pure ?_
  have hq : (fun j : Fin (L.kq + 1) ↦ ev2 M
      (ansAt (a + 2 * L.nh + 9 + 4 * 2 ^ lvN + 9 + 10 + 9 * L.ko + 2 * 1) j)) =
      fun k : Fin (L.kq + 1) ↦ qv.getD k 0 := by
    funext j
    exact (ground_ans hqv (j := j) (by omega)).symm
  have hhi' : ((List.range L.nh).map fun j ↦ ld2 (a + 2 * j)).map (ev2 M) = hi := by
    rw [hhi, List.map_map]
    rfl
  refine ⟨hhi', ?_, hy.symm, ?_, (ground_ans hqv le_rfl).symm, ?_⟩
  · rw [List.map_ofFn]
    congr 1
    funext j
    exact (ground_ans hzv (j := j) (by omega)).symm
  · show posOf M ps = List.ofFn fun k ↦ (Whir.qPos L qv k : ℕ)
    rw [hps, hq]
    rfl
  · show cs.map (ev2 M) = List.ofFn (vals hi (Whir.qPos L qv) rows)
    rw [hcs (Whir.qPos L qv) (by rw [hps, hq]; rfl), hhi', hrows]

/-- **CC-3 proved**: the interface generator re-executes `tailP`. -/
theorem tailHar : TailHarStmt L (tailGen L.nh L.ko L.t) := by
  intro vals posG valsG hpos hvals ht wd i gO gQ hgO hgQ lev wdI lvN a gate c M hgate
  exact hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ hsA_bind (hvals c M _ ps _ gate hgate)
    fun cs hcs ↦ hsA_pure (runsO_tailP L M vals hgO hgQ lev wdI lvN a ps cs hps hcs)

/-! ## One level -/

/-- **One level's cells**: `ℓ` rounds from `a`, then the interface at `a + 27ℓ`, whose value
gadget reads the rounds' cells. -/
def levelGen {kq : ℕ} (nh ko t : ℕ) (posG : (Fin (kq + 1) → C2) → Cell → BM (List Cell))
    (valsG : List RndC → List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2))
    (g ℓ : ℕ) (lev : Level) (wdI lvN a : ℕ) (gate : Cell) : BM (List RndC × TailOutC) :=
  roundsGen g ℓ a gate >>= fun rc ↦
    tailGen nh ko t posG (valsG rc) lev wdI lvN (a + 27 * ℓ) gate >>= fun o ↦ pure (rc, o)

/-- **CC-4 proved**: the level generator re-executes `levelP`. -/
theorem levelHar : LevelHarStmt L (levelGen L.nh L.ko L.t) := by
  intro vals posG valsG hpos hvals g ht wd i gO gQ ℓ hg hgO hgQ lev wdI lvN a gate c M hgate
  unfold levelGen
  rw [roundsGen_eq]
  refine hsA_bind (hsA_pure (P := fun rc ↦ rc = roundsCells ℓ a) rfl) fun rc hrc ↦ ?_
  subst hrc
  refine hsA_bind (P := fun o ↦ ∀ rs, RndsRep M (roundsCells ℓ a) rs →
      RunsO M (layTail L.nh L.ko L.kq L.t lev wdI ht wd lvN gO gQ (a + 27 * ℓ))
        (Whir.tailP L Whir.chalE2 ht wd i gO gQ (vals rs)) (TailRep M o)) ?_ fun o ho ↦ hsA_pure ?_
  · dsimp only [tailGen]
    refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ hsA_bind (P := fun cs ↦
        ∀ rs, RndsRep M (roundsCells ℓ a) rs → ∀ p : Fin L.t → Fin n,
        posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) → cs.map (ev2 M) = List.ofFn (vals rs
          (((List.range L.nh).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)) p
          (rowsOf M (openRows lev wdI (tailOpenAt L.nh L.ko L.kq lvN (a + 27 * ℓ) - 4) L.t))))
      (fun p hh ha rs hrs ↦ hvals c M _ rs hrs _ ps _ gate hgate p hh ha) fun cs hcs ↦
        hsA_pure fun rs hrs ↦ runsO_tailP L M (vals rs) hgO hgQ lev wdI lvN (a + 27 * ℓ) ps cs hps
          (hcs rs hrs)
  · exact runsO_of_eq (by rw [List.append_nil]) (runsO_bind (runsO_roundsP M hg ℓ a) fun rs hrs ↦
      runsO_bind (ho rs hrs) fun o' ho' ↦ runsO_pure (P := LevelRep M (roundsCells ℓ a, o)) ⟨hrs, ho'⟩)

/-! ## The ring group -/

/-- **The ring group's cells**: answers `0–7` (`f`), `8–15` (`g`), `16` (`λ₀`). -/
def ringCells (a : ℕ) : RingC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j), ansAt a 16⟩

/-- **The ring group generator** (no rows). -/
def ringGen (_g a : ℕ) (_gate : Cell) : BM RingC :=
  pure (ringCells a)

theorem runsO_readScalar (M : Mem) (a : ℕ) :
    RunsO M [.b (.k a)] VerifierProgram.readScalar fun _ ↦ True := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨x, rfl, trivial⟩
    | _ => exact absurd hx (by simp [OEvM, EvM])

theorem runsO_ringProg (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    RunsO M (layRing g a) (Ring.ringProg g) (RingRep M (ringCells a)) := by
  intro hpw
  have e : layRing g a = [.b (.k a)] ++ (([.b (.d (a + 1) g)] ++
      (bl ((List.range 16).map fun i ↦ LEv.d (a + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])) := by
    simp [layRing, layItems, bl]
  have hpow : kToNat (lk M (a + 1 + 2)) < 2 ^ (64 - g) := hpw (a + 1) g (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 1) g)] ++
      (bl ((List.range 16).map fun i ↦ LEv.d (a + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 17) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 1)) :: draws M (a + 10) 16 ∧ powOK g (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 16 >>= fun xs ↦ pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 1) g) fun x hx ↦ runsO_bind (runsO_samples M 16 (a + 10))
      fun xs hxs ↦ runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold Ring.ringProg
  refine runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M a) (fun _ _ ↦
    runsO_bind (p := VerifierProgram.sampleChallenges 17) hS fun cs hcs ↦
      runsO_bind (runsO_require hcs.2) fun _ _ ↦ runsO_pure ?_) hpw
  have hf := ans_slice hcs.1 0 8 (by omega)
  have hg' := ans_slice hcs.1 8 8 (by omega)
  simp only [List.drop_zero, Nat.zero_add] at hf
  refine ⟨?_, ?_, ?_⟩
  · show ((List.range 8).map (ansAt a)).map (ev2 M) = (cs.take 8).map e2OfE
    rw [hf, List.map_map]
    rfl
  · show ((List.range 8).map fun j ↦ ansAt a (8 + j)).map (ev2 M) = ((cs.drop 8).take 8).map e2OfE
    rw [hg', List.map_map]
    rfl
  · exact (ground_ansE hcs.1 (j := 16) (by omega)).symm

/-- **CC-5 proved.** -/
theorem ringHar : RingHarStmt ringGen := fun _ hg a _ _ M _ ↦
  hsA_pure (runsO_ringProg M hg a)

end Lvm6.QC

end ScopeLvm6QCWhir

section ScopeLvm6KMultiTw
-- Fast `FE2` and `m2B` twins for the unpacked multi-segment (D = 3, S = 8, packBits = 0) sponge
-- caller (`spCaller6Multi`). Purely Shape-B-local; reuses `Lvm6VTwL`/`Lvm6VTwH`/`Lvm6VTwS`/`Lvm6VM2K`
-- symbolic weight and sumcheck kernels.



set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.KB
open Finset

/-! ## Fast `iotaGB` and unpacked multi-segment layers -/

theorem map_iotaGB {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →+* F')
    (h step : ℕ) (point : List F) (rc : UInt64 → F) :
    φ (iotaGB h step point rc) = iotaGB h step (point.map φ) (fun x => φ (rc x)) := by
  simp only [iotaGB, map_sumF, List.map_map, Function.comp_def, map_mul, map_getD, ← List.map_drop,
    ← map_eqKernelF]

/-- Fast unpacked multi-segment layer tail (`layerTailB`). -/
def fLayerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) : VF LClaim :=
  VF.bind (fE2Reads 3) fun t =>
  VF.guard (decide (c.W.dot (z6 lv.1) (eqKernelAF (z6 lv.1)) (eqKernelAF (lv.1.drop 6)) *
      (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0) = lv.2)) <|
  VF.bind (fE2Sample gC2) fun beta =>
  VF.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], point,
    .tro (z6 lv.1) (eqKernelAF (z6 lv.1)) (laneWA (eqKernelAF (lv.1.drop 6)) beta) (z6_length _) rfl⟩

theorem tw_layerTailMulti (c : LClaim) (point : List FE2) (lv : List FE2 × FE2) (hlv : lv.1.length = 11) :
    TwinF LClaim.dec (layerTailB c.dec (point.map FE2.toE2) (scD lv)) (fLayerTailMulti c point lv) := by
  unfold layerTailB fLayerTailMulti
  refine tw_bind (tw_e2Reads 3) fun t => ?_
  refine tw_guard _ _ ?_ (tw_bind (tw_e2Sample gC2) fun beta => tw_pure ?_)
  · refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
    have hl : ((scD lv).1).length = 11 := by simp [scD, hlv]
    change dotF ((eqKernelF (scD lv).1).take 1600) c.dec.weights * _ = _
    rw [dot_weightedRef _ _ hl, toE2_mul', toE2_dot _ _ (z6_length _), z6_eq (by omega)]
    simp only [← coe_tE, map_add, map_mul, map_one, map_getD, map_eqKernelAF, LClaim.dec,
      scD, List.map_take, List.map_drop]
  · have hl : (lv.1.map FE2.toE2).length = 11 := by simp [hlv]
    simp only [LClaim.dec, WRep.dec, scD, toE2_add', toE2_mul', toE2_getD, List.map_nil]
    rw [z6_eq (by omega), batchWF_outer _ hl, map_laneWA, ← coe_tE, map_eqKernelAF, map_eqKernelAF,
      List.map_take, List.map_drop]

/-- Fast unpacked multi-segment layer (`layer6Multi h step`). -/
def fLayerMulti (h step : ℕ) (c : LClaim) : VF LClaim :=
  VF.bind (fPackRoundsN gC3 c.point (c.value + iotaGB h step c.point c.W.rc)) fun vp =>
  VF.bind (fSumcheck gC3 vp.1 4 (List.replicate LeanVM.Protocol.Verifier.keccakLocalBits none)) fun lv =>
  fLayerTailMulti c vp.2 lv

theorem tw_layer6Multi (h step : ℕ) (c : LClaim) :
    TwinF LClaim.dec (layer6Multi h step c.dec) (fLayerMulti h step c) := by
  unfold layer6Multi fLayerMulti
  have hval : c.dec.value + iotaSB h step c.dec =
      FE2.toE2 (c.value + iotaGB h step c.point c.W.rc) := by
    have hiota : iotaSB h step c.dec = iotaGB h step c.dec.point (rcRefF c.dec.weights) := rfl
    rw [hiota, toE2_add', LClaim.dec]
    congr 1
    rw [← coe_tE, map_iotaGB]
    congr 1
    funext x
    exact (toE2_rc c.W x).symm
  rw [hval]
  refine tw_bind (tw_packRoundsN gC3 c.point _) fun vp => ?_
  refine twP_bind (tw_sumcheckPlainL gC3 4 _ vp.1) fun lv hlv => ?_
  exact tw_layerTailMulti c vp.2 lv hlv

def fLayersMulti (h : ℕ) : List ℕ → LClaim → VF LClaim
  | [], c => VF.pure c
  | step :: steps, c => VF.bind (fLayerMulti h step c) fun c' => fLayersMulti h steps c'

theorem tw_layers6Multi (h : ℕ) : ∀ (steps : List ℕ) (c : LClaim),
    TwinF LClaim.dec (layers6Multi h steps c.dec) (fLayersMulti h steps c)
  | [], _ => tw_pure rfl
  | step :: steps, c => tw_bind (tw_layer6Multi h step c) fun c' => tw_layers6Multi h steps c'

/-! ## Fast unpacked multi-segment first claim, head, input end, and caller -/

def fFirstMulti (inst segment lanesPt output : List FE2) (committed : FE2) : LClaim :=
  ⟨committed + (eqKernelF segment).getD 7 0 * dotF ((eqKernelF lanesPt).take 25) output,
    [], inst ++ segment, .mat (firstWArr lanesPt)⟩

theorem fFirstMulti_dec (inst segment lanesPt output : List FE2) (committed : FE2) :
    (fFirstMulti inst segment lanesPt output committed).dec = firstClaimB (inst.map FE2.toE2)
      (segment.map FE2.toE2) (lanesPt.map FE2.toE2) (output.map FE2.toE2) (FE2.toE2 committed) := by
  simp only [fFirstMulti, LClaim.dec, WRep.dec, firstClaimB, firstWArr_dec]
  simp only [← coe_tE, map_add, map_mul, map_getD, map_eqKernelF, map_dotF, List.map_take,
    List.map_append, List.map_nil]

def midWtMultiF (rseg rlane ϱ : List FE2) : FE2 :=
  ∑ m ∈ range 7, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱ (25 * (m + 1) + l) * eqAtF rlane l

theorem toE2_midWtMultiF (rseg rlane ϱ : List FE2) :
    FE2.toE2 (midWtMultiF rseg rlane ϱ) = midWtB (rseg.map FE2.toE2) (rlane.map FE2.toE2) (ϱ.map FE2.toE2) := by
  simp only [midWtMultiF, midWtB, ← coe_tE, map_mul, map_sum, map_eqAtF]

def fKHead6Multi (h : ℕ) (inst output : List FE2) : VF HeadOutF :=
  VF.bind (fGPoint gSegB 7) fun sl =>
  VF.bind fReadF fun cst =>
  VF.bind (fLayersMulti h (List.range 3) (fFirstMulti inst (sl.take 3) (sl.drop 3) output cst)) fun claim =>
  VF.bind (fSumcheck gC2 cst 3 (List.replicate 8 none)) fun om =>
  VF.bind fReadF fun cout =>
  VF.guard (decide (midWtMultiF (sl.take 3) (sl.drop 3) om.1 * cout = om.2))
    (VF.pure ⟨sl, cst, claim, om.1, cout⟩)

theorem tw_kHead6Multi (h : ℕ) (inst output : List FE2) :
    TwinF HeadOutF.dec (kHead6Multi h (inst.map FE2.toE2) (output.map FE2.toE2))
      (fKHead6Multi h inst output) := by
  unfold kHead6Multi fKHead6Multi
  refine tw_bind (tw_gPoint _ _) fun sl => tw_bind tw_e2Read fun cst => ?_
  rw [← List.map_take, ← List.map_drop, ← fFirstMulti_dec]
  refine tw_bind (tw_layers6Multi _ _ _) fun claim => ?_
  refine tw_bind (tw_sumcheckPlain gC2 3 8 cst) fun om => ?_
  refine tw_bind tw_e2Read fun cout => ?_
  refine tw_guard _ _ ?_ (tw_pure rfl)
  refine Iff.trans (Eq.congr_left ?_) (toE2_eq_iff _ _)
  rw [toE2_mul', toE2_midWtMultiF, List.map_take, List.map_drop]
  rfl

/-- Factored sponge-end sum: computes the 64-slice dot product once per lane (25 times instead of 200). -/
def spFastMulti {F : Type} [Field F] (eSeg eSlot w s : ℕ → F) : F :=
  ∑ l ∈ range 25, (∑ m ∈ range 8, eSeg m * eSlot (25 * m + l)) *
    (∑ z ∈ range 64, w (64 * l + z) * s z)

theorem map_spFastMulti {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (eSeg eSlot w s : ℕ → F) :
    φ (spFastMulti eSeg eSlot w s) = spFastMulti (φ ∘ eSeg) (φ ∘ eSlot) (φ ∘ w) (φ ∘ s) := by
  simp only [spFastMulti, map_sum, map_mul, Function.comp_apply]

theorem spSumMulti_eq (rseg w ϱs s : List E2) :
    ∑ z ∈ range 64, spWtB rseg w ϱs z * s.getD z 0 =
      spFastMulti (eqAtF rseg) (eqAtF ϱs) (fun i => w.getD i 0) (fun i => s.getD i 0) := by
  unfold spWtB spFastMulti
  have hL : ∑ z ∈ range 64, (∑ m ∈ range 8, eqAtF rseg m * ∑ l ∈ range 25, eqAtF ϱs (25 * m + l) *
        w.getD (64 * l + z) 0) * s.getD z 0 =
      ∑ l ∈ range 25, ∑ m ∈ range 8, ∑ z ∈ range 64,
        eqAtF rseg m * eqAtF ϱs (25 * m + l) * (w.getD (64 * l + z) 0 * s.getD z 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]

def spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) : FE2 :=
  let sA := s.toArray
  spFastMulti (eqAtF (c.point.drop h)) (eqAtF ϱ) (fun i => c.weights.getD i 0) (fun i => sA.getD i 0)

theorem toE2_spSumMultiF (h : ℕ) (c : KClaimF) (ϱ s : List FE2) :
    FE2.toE2 (spSumMultiF h c ϱ s) = ∑ z ∈ range 64, spWtB (c.dec.point.drop h) c.dec.weights
      (ϱ.map FE2.toE2) z * (s.map FE2.toE2).getD z 0 := by
  rw [spSumMulti_eq]
  simp only [spSumMultiF]
  rw [← coe_tE, map_spFastMulti]
  simp only [coe_tE]
  congr 1
  all_goals first
    | (funext i; simp [Function.comp, coe_tE, toE2_eqAtF, List.map_drop, toE2_arr_getD, toE2_getD, toE2_optGetD, KClaimF.dec])
    | simp [coe_tE, toE2_getD, KClaimF.dec]

def fSpongeEnd6Multi (h : ℕ) (c : KClaimF) : VF EndOutF :=
  VF.bind (fSumcheck gC2 c.value 3 (List.replicate 8 none)) fun lv =>
  VF.bind (fE2Reads 64) fun s =>
  VF.guard (decide (spSumMultiF h c lv.1 s = lv.2))
    (VF.pure ⟨lv.1, c.point.take h ++ lv.1, s⟩)

theorem tw_spongeEnd6Multi (h : ℕ) (c : KClaimF) :
    TwinF EndOutF.dec (spongeEnd6Multi h c.dec) (fSpongeEnd6Multi h c) := by
  rw [spongeEnd6Multi]
  refine tw_bind (tw_sumcheckPlain gC2 3 8 c.value) fun lv => ?_
  refine tw_bind (tw_e2Reads 64) fun s => ?_
  refine tw_guard _ _ ?_ (tw_pure ?_)
  · exact (Eq.congr_left (toE2_spSumMultiF h c lv.1 s).symm).trans (toE2_eq_iff _ _)
  · simp only [EndOutF.dec, scD, KClaimF.dec, List.map_append, List.map_take]

def fSpongeCore6Multi (h : ℕ) (inst output : List FE2) : VF (HeadOutF × EndOutF) :=
  VF.bind (fKHead6Multi h inst output) fun hd =>
  VF.bind (fSpongeEnd6Multi h (toKF hd.claim)) fun en => VF.pure (hd, en)

theorem tw_spongeCore6Multi (h : ℕ) (inst output : List FE2) :
    TwinF coreD (spongeCore6Multi h (inst.map FE2.toE2) (output.map FE2.toE2))
      (fSpongeCore6Multi h inst output) := by
  unfold spongeCore6Multi fSpongeCore6Multi
  refine tw_bind (tw_kHead6Multi _ _ _) fun hd => ?_
  rw [show (HeadOutF.dec hd).claim = (toKF hd.claim).dec from (toKF_dec _).symm]
  exact tw_bind (tw_spongeEnd6Multi _ _) fun en => tw_pure rfl

def fSpCaller6Multi (h : ℕ) : VF (List FE2 × List FE2 × (HeadOutF × EndOutF)) :=
  VF.bind (fE2Samples gC1 h) fun r =>
  VF.bind (fE2Reads 25) fun v =>
  VF.bind (fSpongeCore6Multi h r v) fun res => VF.pure (r, v, res)

theorem tw_spCaller6Multi (h : ℕ) : TwinF spD (spCaller6Multi h) (fSpCaller6Multi h) := by
  unfold spCaller6Multi fSpCaller6Multi
  exact tw_bind (tw_e2Samples _ _) fun r => tw_bind (tw_e2Reads 25) fun v =>
    tw_bind (tw_spongeCore6Multi _ _ _) fun res => tw_pure rfl

end Lvm6.V

end ScopeLvm6KMultiTw

section ScopeSubfield32Ladder
-- Shape B (`M = 22`, `26x26x24-TIGHT-b224`, `εIB = 2047·2^-139`): the deployed slack ladder of `P17B`
-- over the generic two-OOD threshold ladder (`Lvm6WhirSL`): `wGlueE2`, `den_wGlueE2`, `hglue_E2`,
-- `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS`, and `ladB` (`fold = [6, 4, 4]`,
-- `ht = [26, 25, 23]`, `R = [10, 13, 15]`, `queries = [21, 16, 14]`, `Aends = [2111257, 376494, 49075]`).




/-!
# The slack ladder of shape B (`25x24x24-TIGHT-b228`, `M = 22`)

* `wGlueE2`, `den_wGlueE2`, `hglue_E2`: the two-OOD glue (`λ eq(z, ·) + λ² eq(z', ·) + Σ_k λ^(k+3) col_k`).
* `midEOfWS`, `midOKS_EOfWS`, `finEOfIS`, `finOKS_EOfIS` (at `εIB = 1663·2^-139`).
* **`ladB`** (`midB0L`, `midB1`, `finB`), **`ladB_params`**, **`ladB_ok`** (from `1,490,966 − 6`).
-/

set_option autoImplicit false

namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal

/-! ## The verifier's glue with two OOD points -/

/-- **The verifier's glue with two OOD points** at a deployed level: the running weight, the two OOD weights (`λ`,
`λ²`), the queries' (`λ^(k+3)`). -/
noncomputable def wGlueE2 (κ' ℓ' ko t h : ℕ) (w : WtE.Wt 0) (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.Wt (0 + ℓ') :=
  (κ', fun y ↦ w.2 y + o.lam * eqL o.z y + o.lam ^ 2 * eqL o.z' y +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * colL (ko + 1) (o.ps k) y)

/-- **The glue means `glued2`** for a weight of the level's `κ = ko + 1`. -/
theorem den_wGlueE2 (ko ℓ h κ' ℓ' h' kq t c : ℕ) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (w : WtE.Wt 0) (hw : w.1 = ko + 1)
    (o : TailOut2 E2 ko t (2 ^ h)) :
    WtE.den (wGlueE2 κ' ℓ' ko t h w o) =
      glued2 (tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht) (WtE.den w) o.z o.z'
        o.lam o.ps := by
  obtain ⟨κw, Φ⟩ := w
  simp only at hw
  subst hw
  refine LinearMap.ext fun U ↦ ?_
  show denE κ' _ U = _
  rw [denE_eq_sum_key κ' ℓ' ko hκ]
  simp only [glued2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.sum_apply, smul_eq_mul]
  show _ = denE (m := 0) (ko + 1) Φ (phiE κ' ℓ' ko hκ U) + o.lam * mleEval o.z (keyE κ' ℓ' ko hκ U) +
    o.lam ^ 2 * mleEval o.z' (keyE κ' ℓ' ko hκ U) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 3) * evx (domE h hh) (o.ps k) (phiE κ' ℓ' ko hκ U)
  rw [denE_phiE κ' ℓ' ko hκ hko.le, mleEval_eq_sum, mleEval_eq_sum]
  simp only [evx_phiE κ' ℓ' ko hκ hko.le h hh, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [wGlueE2, add_mul, Finset.sum_mul]
  ring_nf

/-- **`MidOKS.hglue`** at a deployed level. -/
theorem hglue_E2 {ko ℓ κ' ℓ' t h : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (w : WtE.Wt (0 + ℓ))
    (hw : wokE (ko + 1) ℓ w) (rs : List (Rnd E2)) (o : TailOut2 E2 ko t (2 ^ h)) :
    wokE κ' ℓ' (wGlueE2 κ' ℓ' ko t h (wFolds WtE ℓ rs w) o) := by
  refine ⟨rfl, ?_⟩
  have hn : ℓ' + κ' = ko + 1 := by omega
  rw [hn]
  have hΦ : MA (ko + 1) (wFolds (m := 0) WtE ℓ rs w).2 :=
    MA_wFolds ℓ (ko + 1) rs w hw.2
  exact MA_add (MA_add (MA_add hΦ (MA_mul_const _ (MA_eqL o.z))) (MA_mul_const _ (MA_eqL o.z')))
    (MA_sum _ _ fun k _ ↦ MA_mul_const _ (MA_colL _ _))

/-! ## Raw-leaf row-binding encoder (`open-before-lam`, `32` `K`-words = `16` `E2`s per leaf) -/

/-- Pack a `32`-`K`-word leaf row into `16` `E2` elements (`⟨w[2j], w[2j+1]⟩`). -/
def rowToE2 (r : List K) : List E2 :=
  (List.range 16).map fun j ↦ ⟨r.getD (2 * j) 0, r.getD (2 * j + 1) 0⟩

/-- Pack a list of opened leaf rows into `16 * rows.length` `E2` elements. -/
def rowsToE2 (rows : List (List K)) : List E2 :=
  rows.flatMap rowToE2

theorem rowToE2_length (r : List K) : (rowToE2 r).length = 16 := by
  simp [rowToE2]

theorem rowToE2_inj {r₁ r₂ : List K} (h1 : r₁.length = 32) (h2 : r₂.length = 32)
    (heq : rowToE2 r₁ = rowToE2 r₂) : r₁ = r₂ := by
  refine List.ext_getElem (by omega) fun idx hlt1 hlt2 ↦ ?_
  have hj : idx / 2 < 16 := by omega
  have hget := congrArg (fun l : List E2 ↦ l[idx / 2]?) heq
  simp only [rowToE2, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
  have hre := congrArg QuadraticAlgebra.re hget
  have him := congrArg QuadraticAlgebra.im hget
  by_cases hev : idx % 2 = 0
  · have hidx : 2 * (idx / 2) = idx := by omega
    rw [hidx, List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at hre
    exact hre
  · have hidx : 2 * (idx / 2) + 1 = idx := by omega
    rw [hidx, List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at him
    exact him

theorem rowsToE2_inj : ∀ {rows₁ rows₂ : List (List K)},
    rows₁.length = rows₂.length →
    (∀ r ∈ rows₁, r.length = 32) → (∀ r ∈ rows₂, r.length = 32) →
    rowsToE2 rows₁ = rowsToE2 rows₂ → rows₁ = rows₂
  | [], [], _, _, _, _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, hlen, h1, h2, heq => by
    simp only [rowsToE2, List.flatMap_cons] at heq
    have htake := congrArg (List.take 16) heq
    have hdrop := congrArg (List.drop 16) heq
    rw [List.take_left' (rowToE2_length r₁), List.take_left' (rowToE2_length r₂)] at htake
    rw [List.drop_left' (rowToE2_length r₁), List.drop_left' (rowToE2_length r₂)] at hdrop
    have hr := rowToE2_inj (h1 r₁ (by simp)) (h2 r₂ (by simp)) htake
    have hrs := rowsToE2_inj (by simpa using hlen) (fun r h => h1 r (by simp [h]))
      (fun r h => h2 r (by simp [h])) hdrop
    rw [hr, hrs]

/-! ## The deployed levels at thresholds -/

/-- **A deployed level with a next one at thresholds (`open-before-lam`)** (fold threshold `TF`, pair-OOD threshold `TO`,
position threshold `TQ`, post-opening `λ` threshold `TLam`, fold budget `b`, the two-point glue `wGlueE2`). -/
noncomputable def midEOfWS (TF TO TQ TLam b wd' : ℕ) (pl : PLv) (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool)
    (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) : MidLvS E2 WtE (2 ^ h) ℓ (2 ^ h') ℓ' where
  L := tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
  Tf := TF
  TO := TO
  TQ := TQ
  TLam := TLam
  nBind := 16 * t
  rowBind := rowsToE2
  ht := h'
  wd := wd'
  i := i
  t₀ := 1
  par := parOfB b pl i
  A' := A'
  vals := valsE z h ℓ (ko + 1) hh
  wGlue := wGlueE2 κ' ℓ' ko t h
  word := wordE z i (0 + ℓ) h
  WOK := wokE (ko + 1) ℓ

/-- **A deployed level's hypotheses at thresholds (`open-before-lam`, `εIB = 2046·2^-139`)**. -/
theorem midOKS_EOfWS {TF TO TQ TLam b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hTLam : TLam ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hpl : levelCheckB pl i b = true)
    (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hp : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : Params17BS.lamOKT t 2 (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) TLam = true) :
    MidOKS Params17BS.εIB_enn (midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heP := ePosT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ (lvOf pl i).2.2.2.1 hp
  have heL := eLamT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TLam (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hlam
  have heO := eOod2T_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TO (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) hood
  exact {
    hTf := hTF
    hTO := hTO
    hTQ := hTQ
    hTLam := hTLam
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hstab := fun cs c hl ↦ wordE_append z i (0 + ℓ) h cs c hl
    hread := fun rs h₀ _ ps rows hans hi ↦ hread_valsE z i h ℓ (ko + 1) hh rs h₀ ps rows hans hi
    hgap := hgap
    heO := heO.trans_lt Params17BS.εIB_lt_one
    heOT := heO
    heP := by dsimp only [midEOfWS]; rw [hA]; exact heP.trans_lt Params17BS.εIB_lt_one
    hePT := by dsimp only [midEOfWS]; rw [hA]; exact heP
    heL := heL.trans_lt Params17BS.εIB_lt_one
    heLT := heL
    hi' := rfl
    hdom' := rfl
    hd' := rfl
    hWH := fun w hw rs hi ↦ hWH_E hko.le w hw rs hi
    hglue := fun w hw rs o ↦ hglue_E2 hκ w hw rs o
    den_wGlue := fun w hw rs o ↦ den_wGlueE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht
      (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) o }

/-- **The final level at thresholds** (fold threshold `TF`, query threshold `TQ`, fold budget `b`). -/
noncomputable def finEOfIS (TF TQ b : ℕ) (pl : PLv) (i κ ℓ h kq t c : ℕ) (hκ : κ < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) :
    FinLvS E2 WtE (2 ^ h) ℓ where
  Fv := finE2 κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht
  Tf := TF
  Tq := TQ
  i := i
  t₀ := 1
  par := parOfB b pl i
  fv := fvE false h ℓ hh
  chk := chkDirect κ
  word := wordE false i (0 + ℓ) h
  WOK := wokE κ ℓ

/-- **The final level's hypotheses at thresholds** (`εIB = 2046·2^-139`). -/
theorem finOKS_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKS Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht) ((lvOf pl i).2.2.2.1 - ℓ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hN, hD, hk] at h1
  rw [hk] at h2 h3 h4 h5 h6
  have hA : aOut (fun s ↦ (parOfB b pl i s).A) ((lvOf pl i).2.2.2.1 - ℓ) 1 ℓ = (lvOf pl i).2.2.2.1 := h6
  have heF := eFinT_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) TQ (lvOf pl i).2.2.2.1 hq
  exact {
    hTf := hTF
    hTq := hTQ
    hpar := h1
    he := h2
    heT := h3
    hchain := h4
    ha := h5
    hread := fun h₀ _ rs ps rows hans ↦ hread_fvE false i h ℓ hh rs h₀ ps rows hans
    hchk := fun w σ hw rs s ↦ hchk_direct (le_of_lt hκ) w hw σ rs s
    heF := by dsimp only [finEOfIS]; rw [hA]; exact heF.trans_lt Params17BS.εIB_lt_one
    heFT := by dsimp only [finEOfIS]; rw [hA]; exact heF }

/-- Pointwise canonical agreement of `valsE`. -/
theorem hcom_valsE (z : Bool) (i h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (cs : List (ℕ × ℕ × Word)) (wd0 : ℕ) (Wc : Word) (hc0 : cs[i]? = some (h, wd0, Wc))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (r : Fin t)
    (heq : rows.getD r.val [] = Wc (ps r).val) :
    valsE z h ℓ κ hh rs hi ps rows r =
      foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r) - (highF κ ℓ hi).eval (domE h hh (ps r)) := by
  rw [valsE, foldsQ_eq_foldRowE]
  congr 2
  funext v
  simp only [wordE, hc0, rowAt, heq, Nat.mod_eq_of_lt (ps r).isLt]

/-- Pointwise canonical agreement of `fvE`. -/
theorem hcom_fvE (z : Bool) (i h ℓ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Rnd E2))
    (cs : List (ℕ × ℕ × Word)) (wd0 : ℕ) (Wc : Word) (hc0 : cs[i]? = some (h, wd0, Wc))
    (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (r : Fin t)
    (heq : rows.getD r.val [] = Wc (ps r).val) :
    fvE z h ℓ hh rs ps rows r = foldsQ (domE h hh) ℓ rs (wordE z i (0 + ℓ) h cs) lane0 (ps r) := by
  rw [fvE, foldsQ_eq_foldRowE]
  congr 1
  funext v
  simp only [wordE, hc0, rowAt, heq, Nat.mod_eq_of_lt (ps r).isLt]

/-- **MCHG-Merkle adaptive hypotheses for a deployed mid level (`open-before-lam`, `εIB = 2046·2^-139`)**. -/
theorem midOKSMchg_EOfWS {TF TO TQ TLam b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTO : TO ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64)
    (hTLam : TLam ≤ 2 ^ 64) (wd' : ℕ)
    {pl : PLv} (i ko ℓ h κ' ℓ' h' kq t c A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ (ko + 1) - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hgap : 2 ^ h' * (2 ^ κ' - 1 + ℓ') < A' * A')
    (hood : Params17BS.oodPairOK (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) (ko + 1) TO = true)
    (hp : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hlam : Params17BS.lamOKT t 2 (jl (2 ^ h') A' (2 ^ κ' - 1 + ℓ')) TLam = true)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hp_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Params17BS.deltaA i - 1) ^ t * 2 ^ 128) ≤
      Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    MidOKSMchg Params17BS.εIB_enn (midEOfWS TF TO TQ TLam b wd' pl i ko ℓ h κ' ℓ' h' kq t c A' z hκ hko hℓ hℓ' hh hh' hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) (i + 1) (domE h' hh') (2 ^ κ' - 1 + ℓ') (wokE κ' ℓ') := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := midOKS_EOfWS hTF hTO hTQ hTLam wd' i ko ℓ h κ' ℓ' h' kq t (Params17BS.mchgDrawC i) A' z
    hκ hko hℓ hℓ' hh hh' hc hch ht hpl hadm hN hD hk hgap hood hp hlam
  have hePM := ePosT_tailE2_le (hκ := hκ) (hko := hko) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh)
    (hh' := hh') (hc := hc) (hch := hch) (ht := ht) TQ ((lvOf pl i).2.2.2.1 + Params17BS.deltaA i) hp_mchg
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [midEOfWS]; rw [h6]; exact hA1
    hePT_mchg := by dsimp only [midEOfWS]; rw [h6]; exact hePM
    hcom := fun rs cs wd0 Wc _ hc0 hi ps rows r _ heq ↦
      hcom_valsE z i h ℓ (ko + 1) hh rs cs wd0 Wc hc0 hi ps rows r heq }

/-- **MCHG-Merkle adaptive hypotheses for the deployed final level** (`εIB = 2046·2^-139`). -/
theorem finOKSMchg_EOfIS {TF TQ b : ℕ} (hTF : TF ≤ 2 ^ 64) (hTQ : TQ ≤ 2 ^ 64) {pl : PLv} {i : ℕ}
    (hpl : levelCheckB pl i b = true) (hadm : Params17BS.admitsT b TF = true) (κ ℓ h kq t c : ℕ)
    (hκ : κ < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64)
    (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hc_eq : Params17BS.mchgDrawC i = c)
    (hN : roundN (lvOf pl i).1 (lvOf pl i).2.1 = 2 ^ h)
    (hD : roundD (lvOf pl i).1 (lvOf pl i).2.2.1 = 2 ^ κ - 1 + ℓ) (hk : (lvOf pl i).2.2.1 = ℓ)
    (hq : 2048 * TQ * (((lvOf pl i).2.2.2.1 - 1) ^ t * 2 ^ 128) ≤ Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t)
    (hA1 : 1 ≤ (lvOf pl i).2.2.2.1)
    (hq_mchg : 2048 * TQ * (((lvOf pl i).2.2.2.1 + Params17BS.deltaA i - 1) ^ t * 2 ^ 128) ≤
      Params17BS.epsIBNum * 2 ^ 64 * (2 ^ h) ^ t) :
    FinOKSMchg Params17BS.εIB_enn (finEOfIS TF TQ b pl i κ ℓ h kq t c hκ hℓ hℓ' hh hc hch ht)
      ((lvOf pl i).2.2.2.1 - ℓ) := by
  subst hc_eq
  obtain ⟨_, _, _, _, _, h6⟩ := levelRounds_okOfB (F := E2) card_E2 hpl hadm
  rw [hk] at h6
  have hbase := finOKS_EOfIS hTF hTQ hpl hadm κ ℓ h kq t (Params17BS.mchgDrawC i) hκ hℓ hℓ' hh hc hch ht hN hD hk hq
  have heFM := eFinT_finE2_le (hκ := hκ) (hℓ := hℓ) (hℓ' := hℓ') (hh := hh) (hc := hc) (hch := hch)
    (ht := ht) TQ ((lvOf pl i).2.2.2.1 + Params17BS.deltaA i) hq_mchg
  exact {
    base := hbase
    hc := hc
    hch := hch
    ht := ht
    hpos_eq := rfl
    hA := by dsimp only [finEOfIS]; rw [h6]; exact hA1
    heFT_mchg := by dsimp only [finEOfIS]; rw [h6]; exact heFM
    hcom := fun rs cs wd0 Wc _ hc0 ps rows r _ heq ↦
      hcom_fvE false i h ℓ hh rs cs wd0 Wc hc0 ps rows r heq
    hchk_ret := fun w σ rs s ↦ ⟨_, rfl⟩
    hchk_ok := fun w σ hw rs s hret ↦ by
      simp only [finEOfIS, chkDirect, VerifierProgram.ret.injEq, decide_eq_true_eq] at hret
      dsimp only [finEOfIS, finE2]
      rwa [den_fpolyE hκ.le (wFolds WtE ℓ rs w) (by rw [wFolds_fst]; exact hw.1) s] }

end Lvm6.Subfield32.Deployed

namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS

/-- **Level 2 (final) of the slack ladder (`T0-3L-S6D4-Mid` `[25, 24, 24]`)**: index 2, `κ = 7`, `ℓ = 4`, `2^24` positions,
`kq = 2`, 13 openings of 5 positions a draw, fold threshold `foldT[2]` at need `48729`, query threshold `queryT[2]`. -/
noncomputable def finB : Lvm6.Whir.FinLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.finEOfIS (foldT.getD 2 0) (queryT.getD 2 0) (foldNeed.getD 2 0) Lvm6.Params17BS.levels 2 7 4 24 2 13 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 1 of the slack ladder (`T0-3L-S6D4-Mid` `[25, 24, 24]`)**: index 1, `ko = 10`, 4 fold rounds, `2^24` positions,
next `κ' = 7` (4 rounds, row width 32) on `2^24`, `kq = 3`, 17 openings of 5 positions a draw, start agreement of
level 2 `A' = 50,397 − 4`, fold threshold `foldT[1]` at need `50457`, pair-OOD at `2^64`, position threshold `queryT[1]`,
post-opening `λ` threshold `lamT[1]`. -/
noncomputable def midB1 : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 24) 4 (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS (foldT.getD 1 0) (2 ^ 64) (queryT.getD 1 0) (lamT.getD 1 0) (foldNeed.getD 1 0) 32 Lvm6.Params17BS.levels
    1 10 4 24 7 4 24 3 17 5 (50397 - 4) false (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Level 0 of the slack ladder (`T0-3L-S6D4-Mid` `[25, 24, 24]`)**: index 0 (the stack, `z = true`), `ko = 14`, 6 fold rounds,
`2^25` positions (`R = 10`), next `κ' = 11` (4 rounds, row width 32) on `2^24`, `kq = 4`, 22 openings of 5
positions a draw, start agreement of level 1 `A' = 188,987 − 4`, fold threshold `foldT[0]` at need `51069`,
pair-OOD at `2^64`, position threshold `queryT[0]`, post-opening `λ` threshold `lamT[0]`. -/
noncomputable def midB0L : Lvm6.Whir.MidLvS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) 6 (2 ^ 24) 4 :=
  Lvm6.Subfield32.Deployed.midEOfWS (foldT.getD 0 0) (2 ^ 64) (queryT.getD 0 0) (lamT.getD 0 0) (foldNeed.getD 0 0) 32 Lvm6.Params17BS.levels
    0 14 6 25 11 4 24 4 22 5 (188987 - 4) true (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The slack ladder at `P17B` (`T0-3L-S6D4-Mid` `[25, 24, 24]`)**. -/
noncomputable def ladB : Lvm6.Whir.LadS LeanVM.Parameters.E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) 6 :=
  .mid midB0L (.mid midB1 (.fin finB))

/-- The ladder's literals are the slack ledger's: thresholds, needs, ends, queries, and `P17B`'s heights and folds. -/
theorem ladB_params : foldT.length = 3 ∧ queryT.length = 3 ∧ lamT.length = 2 ∧
    oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    foldNeed = [51069, 50457, 48729] ∧ queries = [22, 17, 13] ∧
    (List.range 3).map (fun i ↦ (Lvm6.Whir.lvOf levels i).2.2.2.1) = [1055113, 188987, 50397] ∧
    P17B.levels.map (fun l => (l.ht, l.fold)) = [(25, 6), (24, 4), (24, 4)] := by
  decide +kernel

/-- **The slack ladder's hypotheses** at `εIB = epsIBNum·2^-139`, from level 0's start agreement `1,055,113 − 6`. -/
theorem ladB_ok : Lvm6.Whir.LadOKS Lvm6.Params17BS.εIB_enn ladB (1055113 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by decide) (by norm_num) (by decide) (by decide) 32
      0 14 6 25 11 4 24 4 22 5 (188987 - 4) true
      _ _ _ _ _ _ _ _ _ hc0 ha0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKS_EOfWS (by decide) (by norm_num) (by decide) (by decide) 32
      1 10 4 24 7 4 24 3 17 5 (50397 - 4) false
      _ _ _ _ _ _ _ _ _ hc1 ha1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKS_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2 7 4 24 2 13 5 _ _ _ _ _ _ _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **MCHG-Merkle adaptive hypotheses for `ladB`** (`εIB = epsIBNum·2^-139`, `open-before-lam`, `A_eff = A_end + ΔA`). -/
theorem ladB_ok_mchg : Lvm6.Whir.LadOKSMchg Lvm6.Params17BS.εIB_enn ladB 25 (1055113 - 6) := by
  have hc := Lvm6.Whir.slackChecks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hc
  obtain ⟨hc0, ha0⟩ := hc 0 (by norm_num)
  obtain ⟨hc1, ha1⟩ := hc 1 (by norm_num)
  obtain ⟨hc2, ha2⟩ := hc 2 (by norm_num)
  refine ⟨⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩, ⟨rfl, fun _ ↦ ?_⟩⟩
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by decide) (by norm_num) (by decide) (by decide) 32
      0 14 6 25 11 4 24 4 22 5 (188987 - 4) true _ _ _ _ _ _ _ _ _ rfl hc0 ha0
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.midOKSMchg_EOfWS (by decide) (by norm_num) (by decide) (by decide) 32
      1 10 4 24 7 4 24 3 17 5 (50397 - 4) false _ _ _ _ _ _ _ _ _ rfl hc1 ha1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Lvm6.Subfield32.Deployed.finOKSMchg_EOfIS (by decide +kernel) (by decide +kernel) hc2 ha2
      7 4 24 2 13 5 _ _ _ _ _ _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lvm6.Subfield32.Deployed

end ScopeSubfield32Ladder

section ScopeLvm6XDescBack
-- lvm6 DP6 (F-X8b-2): the opening read backwards, per level and per round, against the descent's decoder. Per
-- round, the decoded tuple *is* the backward chain's (FD1 on the first `d + 3` agreement positions recovers every
-- near tuple of that set: `descend6_near`), so the descent needs no MCA condition (`GoodL`), only W1's `ClaimBack`;
-- per level, `LvBack` exposes the start tuple's facts at every level of the ladder (`lvBack_of_open`, openBack's
-- proof). New.



/-!
# The backward chain, exposed per level and per round

* **`descend6_near`** (one round): if `T` is a near tuple of `Q` on `agree P (fold Q)` (W1's `NearT`: degree `≤ d`,
  at most one column lost) and `Tc` holds `P`'s coefficients, the descent's step `stepD` holds `T`'s coefficients.
  Uniqueness per round: the decoded tuple is every such `T`, so two near tuples of one agreement set coincide
  (`nearT_unique`, by `card_agree_inter_le` through the decoder).
* **`roundsBackD`** (a level's rounds): W1's `roundsBack` with the descent: from `GoodRs` (one `ClaimBack` a round),
  a start tuple `P` held as coefficients `Tc` with the start facts, the level's decoded coefficients
  `descD … (rs.map (α, β)) Q Tc` hold a tuple `T` of degree `≤ d` with `a ≤ |agree T Q|` and `W T = σ`.
* **`StartOK`**, **`LvBack`**: per level of a ladder, the rounds' `GoodRs` and the start tuple's facts (final level:
  the final polynomial; mid level: `cand hi U` for **every** tuple `U` of the next level's list satisfying the next
  claim). **`lvBack_of_open`**: `OpenSem` gives `LvBack` (openBack's proof, per level). **`openBack_of_lvBack`**:
  `LvBack` gives openBack's first-level tuple (so `LvBack` keeps all of openBack's content).
-/

set_option autoImplicit false

namespace Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

/-- **One round, against a near tuple**: FD1 on the first `d + 3` positions where the decoded folded tuple `P`
agrees with the fold returns the coefficients of any near tuple `T` of `Q` on that agreement set. -/
theorem descend6_near {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    {Tc : CT F m} (hR : RepT d Tc P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T) : RepT d (stepD b N d dom Q (α, β) Tc) T := by
  classical
  obtain ⟨hnd, hlen, hS⟩ := agreeS_spec (k := d + 1) (good := goodAt d Tc (foldQ dom α β Q)) (dom := dom)
    (w := foldQ dom α β Q) (T := P) (fun i h ↦ by
      have hR' : ∀ u, P u = _ := hR
      simp only [goodAt, mem_agree, hR', eval_dom hdom, wAtN, h, ↓reduceDIte]) (by omega)
  intro v
  obtain ⟨c, hc⟩ := exists_novel (by omega) hd (T v) (hT.1 v)
  have hone : ∃ e, ∀ j ∈ agreeS ℓ (d + 1) (goodAt d Tc (foldQ dom α β Q)), j ≠ e →
      wAtN (Q v) j = encN ptK c j := by
    have hl : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1 := hT.2
    have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
        (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ ((agree dom P (foldQ dom α β Q)).filter fun x ↦
          ∃ v, (T v).eval (dom x) ≠ Q v x) → wAtN (Q v) j = encN ptK c j := by
      intro j h hA hb
      have hv : (T v).eval (dom ⟨j, h⟩) = Q v ⟨j, h⟩ := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨hA, v, hne⟩)
      rw [wAtN, dite_cond_eq_true (eq_true h), ← hv, hc, eval_dom hdom]
    by_cases hne : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hne ⟨_, hm⟩
  have hdec := fd1F_correct b hN hN64 hnd hlen (fun j hj ↦ (hS j hj).1) hone
  rw [hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := hdec x (by omega)
  simp only [x.2, ↓reduceDIte] at hx
  simp only [stepD, hx]

include b in
/-- **Uniqueness per round**: two near tuples of `Q` on the agreement set of a tuple `P` with the fold (at least
`d + 3` columns) coincide (both are the decoder's output; `ℓ + 1 ≤ 64` for FD1). -/
theorem nearT_unique {m d : ℕ} (hℓ : ℓ + 1 ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    (hP : DegLE d P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T T' : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T)
    (hT' : NearT dom Q d (agree dom P (foldQ dom α β Q)) T') : T = T' := by
  obtain ⟨Tc, hR⟩ : ∃ Tc : CT F m, RepT d Tc P := by
    choose c hc using fun u ↦ exists_novel (by omega) hd (P u) (hP u)
    exact ⟨fun u x ↦ if h : x < d + 1 then c u ⟨x, h⟩ else 0, fun u ↦ by
      rw [hc u]; exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]⟩
  have h1 := descend6_near b (N := ℓ + 1) le_rfl hℓ hd hdom hR hA hT
  have h2 := descend6_near b (N := ℓ + 1) le_rfl hℓ hd hdom hR hA hT'
  funext v
  rw [h1 v, h2 v]

omit [Algebra BF64 F] in
/-- The pairs of the rounds, head first. -/
theorem headD_map_ab (rs : List (Rnd F)) :
    (rs.map fun r ↦ (r.α, r.β)).headD (0, 0) = ((rs.headD default).α, (rs.headD default).β) := by
  cases rs <;> rfl

theorem descD_succ_map {m N d j : ℕ} (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + (j + 1))) (Tc : CT F m) :
    descD b N d dom (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q Tc =
      stepD b N d dom Q ((rs.headD default).α, (rs.headD default).β)
        (descD b N d dom j (rs.tail.map fun r ↦ (r.α, r.β))
          (foldQ dom (rs.headD default).α (rs.headD default).β Q) Tc) := by
  cases rs <;> rfl

/-- **A level's rounds, backwards, on the descent's decoder**: from `GoodRs` (one `ClaimBack` a round, thresholds
`≥ d + 3`) and a start tuple `P` held as coefficients `Tc` with W1's start facts, the level's decoded coefficients
hold a tuple `T` of degree `≤ d` agreeing with the level's word on `a` columns and satisfying the level's claim. -/
theorem roundsBackD [Fintype F] [DecidableEq F] {Ar : ℕ → ℕ} {N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + j)) (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
    ∀ (Tc : CT F m) (P : Tup F m), RepT d Tc P → DegLE d P →
      aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), RepT d (descD b N d dom j (rs.map fun r ↦ (r.α, r.β)) Q Tc) T ∧ DegLE d T ∧
        a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, _, Tc, P, hR, hP, hA, hW => ⟨P, hR, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hR₁, hT₁, hA₁, hW₁⟩ := roundsBackD hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
      (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
    obtain ⟨T, hN', hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    have h3t := h3 t le_rfl (by omega)
    refine ⟨T, ?_, hN'.1, ?_, hWT⟩
    · rw [descD_succ_map]
      exact descend6_near b hN hN64 hd hdom hR₁ (by omega) hN'
    · have h1 := card_le_agree_of_nearT dom hN'
      have h2 := ha (Nat.succ_pos j)
      omega

end

end Lvm6.X

namespace Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

/-- **A level's start facts** for a start tuple `P` (one lane): degree, agreement with the word folded by the level's
rounds at the level's output threshold, the folded claim. -/
def StartOK {n ℓ : ℕ} (dom : Fin n ↪ F) (d : ℕ) (Ar : ℕ → ℕ) (t₀ : ℕ) (Q : Wd F n (0 + ℓ))
    (W : Tup F (0 + ℓ) →ₗ[F] F) (σ : F) (a : ℕ) (rs : List (Rnd F)) (P : Tup F 0) : Prop :=
  DegLE d P ∧ aOut Ar a t₀ ℓ ≤ (agree dom P (foldsQ dom ℓ rs Q)).card ∧ foldsW ℓ rs W P = foldsC ℓ rs σ

/-- **The opening backwards, per level**: each level's rounds `GoodRs` and its start facts (final level: the final
polynomial; mid level: the candidate `cand hi U` of **every** tuple `U` of the next level's list satisfying the
next level's claim), the next level likewise. -/
def LvBack : {n ℓ : ℕ} → Lad F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → Prop
  | _, ℓ, .fin V, w, σ, a, cs =>
    ∃ (rs : List (Rnd F)) (s : _),
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      StartOK V.Fv.dom V.Fv.d (fun t ↦ (V.par t).A) V.t₀ (V.word (cs.take (V.i + 1))) (WI.den w) σ a rs
        (V.Fv.fpoly s)
  | _, ℓ, .mid M rest, w, σ, a, cs =>
    ∃ (rs : List (Rnd F)) (o : TailOut F M.L.ko M.L.t _),
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      LvBack rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedC (foldsC ℓ rs σ) o.y o.lam o.c) M.A' cs ∧
      ∀ U, DegLE rest.d U → M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card →
        WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedC (foldsC ℓ rs σ) o.y o.lam o.c →
        StartOK M.L.dom M.L.d (fun t ↦ (M.par t).A) M.t₀ (M.word (cs.take (M.i + 1))) (WI.den w) σ a rs
          (M.L.cand o.hi U)

/-- **`OpenSem` gives the per-level facts** (openBack's proof, without the backward composition). -/
theorem lvBack_of_open : ∀ {n ℓ : ℕ} (lad : Lad F WI n ℓ) (a : ℕ), LadOK I εmax lad a →
    ∀ (w : WI.Wt (0 + ℓ)) (σ : F) (cs : List (ℕ × ℕ × Word)) (l : List Ev), lad.WOK w →
      OpenSem WI I lad w σ a cs l → LvBack lad w σ a cs
  | _, ℓ, .fin V, a, _, w, σ, cs, l, hw, hs => by
    obtain ⟨rs, l₁, l₂, -, -, hG, s, l₃, l₄, -, -, hA, hC⟩ := hs
    have hC' := hC hw
    rw [den_wFolds] at hC'
    exact ⟨rs, s, hG, V.Fv.fdeg s, hA, hC'⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, cs, l, hw, hs => by
    obtain ⟨h, hrest⟩ := hok
    obtain ⟨rs, l₁, l₂, -, -, hG, o, l₃, l₄, -, -, htf, hs'⟩ := hs
    obtain ⟨-, htb, hc⟩ := htf
    refine ⟨rs, o, hG, lvBack_of_open rest M.A' hrest _ _ cs l₄ (h.hglue w hw rs o) hs', fun U hU hUa hUw ↦ ?_⟩
    rw [h.den_wGlue w hw rs o, hc] at hUw
    have hi : rest.i + 1 = M.i + 2 := by rw [h.hi']
    rw [hi, h.hdom'] at hUa
    rw [h.hd'] at hU
    obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
    have hq0 := congrFun hq 0
    simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
    have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
      rw [TailIface.cand, map_add, h.hWH w hw rs o.hi, add_zero]
      exact sub_eq_zero.mp hq0
    rw [den_wFolds] at hWc
    exact ⟨M.L.cand_deg U o.hi hU, hA, hWc⟩

/-- **The per-level facts give openBack's first-level tuple** (W1's `roundsBack` per level, last level first). -/
theorem openBack_of_lvBack : ∀ {n ℓ : ℕ} (lad : Lad F WI n ℓ) (a : ℕ), LadOK I εmax lad a →
    ∀ (w : WI.Wt (0 + ℓ)) (σ : F) (cs : List (ℕ × ℕ × Word)), LvBack lad w σ a cs →
      ∃ U : Tup F (0 + ℓ), DegLE lad.d U ∧ a ≤ (agree lad.dom U (lad.word (cs.take (lad.i + 1)))).card ∧
        WI.den w U = σ
  | _, ℓ, .fin V, a, hok, w, σ, cs, hb => by
    have hok' : FinOK I εmax V a := hok
    obtain ⟨rs, s, hG, hP, hA, hC⟩ := hb
    exact roundsBack V.Fv.dom ℓ V.t₀ rs _ _ σ a hG hok'.hchain hok'.ha (V.Fv.fpoly s) hP hA hC
  | _, ℓ, .mid M rest, a, hok, w, σ, cs, hb => by
    obtain ⟨h, hrest⟩ := hok
    obtain ⟨rs, o, hG, hb', hS⟩ := hb
    obtain ⟨U, hU, hUa, hUw⟩ := openBack_of_lvBack rest M.A' hrest _ _ cs hb'
    obtain ⟨hP, hA, hC⟩ := hS U hU hUa hUw
    exact roundsBack M.L.dom ℓ M.t₀ rs _ _ σ a hG h.hchain h.ha (M.L.cand o.hi U) hP hA hC

end Ladder

end Lvm6.Whir

end ScopeLvm6XDescBack
