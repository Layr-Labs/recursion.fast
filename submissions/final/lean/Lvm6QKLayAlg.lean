import Lvm6QKHead
import LvmQEqKeccakAlgG

-- Lvm6QKMid.lean
section
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
open Finset
variable {c:Ctx} {M:Mem}
theorem hs_and {α:Type} {m:BM α} {P Q:α→Prop} (hP:Hs c M m P) (hQ:Hs c M m Q) :
    Hs c M m fun a ↦ P a∧Q a:=fun p h ↦ ⟨hP p h,hQ p h⟩
theorem lsum_range' (f:ℕ→E2) (n:ℕ):((List.range n).map f).sum = ∑ i∈range n,f i:=by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
theorem ev2_getD {l:List C2} {L:List E2} (h:l.map (ev2 M)=L) {i:ℕ} (hi:i < L.length) :
    ev2 M (l.getD i default)=L.getD i 0:=by
  have hl:i < l.length:=by rw [← h,List.length_map] at hi; exact hi
  rw [← h,List.getD_eq_getElem _ _ hl,List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_map]
def midProgMulti (rseg rlane:List E2) (cst:E2):VerifierProgram (List E2 × E2) :=
  sumcheckE2 gC2 cst 3 (List.replicate 8 none) >>= fun om ↦ e2Read >>= fun cout ↦
  VerifierProgram.require (Lvm6.KB.midWtB rseg rlane om.1 * cout=om.2) >>= fun _ ↦ pure (om.1,cout)
def midItemsMulti:List Item:=rep 8 (rnd 2 2) ++ [.E 1]
theorem layEnd_rep8 (q:ℕ):layEnd (rep 8 (rnd 2 2)) q=q + 112:=by
  simp only [rep,rnd,List.replicate,List.flatten,List.append_eq,List.cons_append,
    List.nil_append,List.append_nil,layEnd]
def spMidGMulti (q:ℕ) (cst:C2) (rseg lanes:List C2) (gate:Cell):BM (List C2 × C2) :=
  sc2 8 q cst >>= fun om ↦
  let cout:=ld2 (q + 112)
  g2Zero cout >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] om.1 >>= fun tab ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (tab.getD (25 * (m + 1) + l) default,lanes.getD l default))) (List.range 7) >>= fun ms ↦
  g2Dot z ((List.range 7).map fun m ↦ (segs.getD m default,ms.getD m default)) >>= fun w ↦
  g2Mul w cout om.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦ pure (om.1,cout)
theorem hsM_mapB {α:Type} (f:α→BM C2) (g:α→E2) : ∀ l:List α,
    (∀ a∈l,Hs c M (f a) fun r ↦ ev2 M r=g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M)=l.map g
  | [],_ => hs_pure rfl
  | a :: l,hf => hs_bind (hf a (by simp)) fun r hr ↦
    hs_bind (hsM_mapB f g l fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) fun rs hrs ↦
      hs_pure (by rw [List.map_cons,List.map_cons,hr,hrs])
theorem spMidMulti_har (q:ℕ) (cst:C2) (rseg lanes:List C2) (rsegV rlane:List E2)
    (hrs:rsegV.length=3) (hrseg:rseg.map (ev2 M)=rsegV)
    (hrl:rlane.length=5) (hlan:lanes.map (ev2 M)=eqKernelF rlane)
    (gate:Cell) (hg:gate.val M=1) :
    HsA c M (spMidGMulti q cst rseg lanes gate) fun o ↦
      Runs M (layItems midItemsMulti q) (midProgMulti rsegV rlane (ev2 M cst))
        (fun r ↦ r.1=o.1.map (ev2 M)∧r.2=ev2 M o.2):=by
  unfold spMidGMulti
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c:=c) 2 (by norm_num) 8 q cst) (hs_sc2 8 q cst)))
    fun om hh ↦ ?_
  obtain ⟨hom,homs,-⟩:=hh
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] om.1)) fun tab htab ↦
    hsA_bind (hsA_of_hs (hs_g2EqTab hz [one] rseg)) fun segs hsegs ↦ ?_
  rw [hz,add_zero] at hone
  have htab':=eqTab_ev2 hone _ htab
  have hsegs':=eqTab_ev2 hone _ hsegs
  rw [hrseg] at hsegs'
  have hms:Hs c M (mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
      (tab.getD (25 * (m + 1) + l) default,lanes.getD l default))) (List.range 7))
      (fun ms ↦ ms.map (ev2 M)=(List.range 7).map fun m ↦
        ∑ l∈range 25,ev2 M (tab.getD (25 * (m + 1) + l) default) * ev2 M (lanes.getD l default)) :=
    hsM_mapB _ _ _ fun m _ ↦ hs_mono (hs_g2Dot z _) fun r hr ↦ by
      rw [ev2,hr,hz,zero_add,ev2_sum,List.map_map,List.map_map,← lsum_range']
      congr 1
      exact List.map_congr_left fun l _ ↦ by simp [ev2,FE2.fe2_mul_eq]
  refine hsA_bind (hsA_of_hs hms) fun ms hms' ↦
    hsA_bind (hsA_of_hs (hs_g2Dot _ _)) fun w hw ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk:ev2 M w * ev2 M (ld2 (q + 112))=ev2 M om.2:=by
    have h0:w.val M * (ld2 (q + 112)).val M=om.2.val M:=by
      rw [he] at hE
      linear_combination hE - om.2.val M * CharTwo.two_eq_zero (R:=FE2)
    simp only [ev2,← FE2.fe2_mul_eq,h0]
  have hlen:(om.1.map (ev2 M)).length=8:=by
    rw [homs,List.map_map,List.length_map,sc2Ans_length]
  have hw':ev2 M w=Lvm6.KB.midWtB rsegV rlane (om.1.map (ev2 M)):=by
    rw [ev2,hw,hz,zero_add,ev2_sum,List.map_map,List.map_map,lsum_range',Lvm6.KB.midWtB]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm':m < 7:=mem_range.mp hm
    have h1:ev2 M (segs.getD m default)=eqAtF rsegV m:=by
      rw [ev2_getD hsegs' (by rw [eqKernelF_length,hrs]; norm_num; omega),eqKernelF_getD,
        if_pos (by rw [hrs]; norm_num; omega)]
    have h2:ev2 M (ms.getD m default) =
        ∑ l∈range 25,eqAtF (om.1.map (ev2 M)) (25 * (m + 1) + l) * eqAtF rlane l:=by
      rw [ev2_getD hms' (by simp [hm']),List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_range hm']
      simp only [Option.map_some,Option.getD_some]
      refine sum_congr rfl fun l hl ↦ ?_
      have hl':l < 25:=mem_range.mp hl
      rw [ev2_getD htab' (by rw [eqKernelF_length,hlen]; norm_num; omega),
        ev2_getD hlan (by rw [eqKernelF_length,hrl]; norm_num; omega),
        eqKernelF_getD,eqKernelF_getD,if_pos (by rw [hlen]; norm_num; omega),
        if_pos (by rw [hrl]; norm_num; omega)]
    simp only [Function.comp_apply,FE2.fe2_mul_eq]
    exact congrArg₂ (· * ·) h1 h2
  intro hpw evs hev
  rw [show layItems midItemsMulti q=layItems (rep 8 (rnd 2 2)) q ++ (layItems [.E 1] (q + 112) ++ []) by
    rw [midItemsMulti,layItems_append,layEnd_rep8,List.append_nil]] at hpw hev
  refine runs_bind (hom) (fun omv homv ↦ runs_bind (runs_e2Read' M (q + 112)) fun cout hcout ↦
    runs_bind' (l₁:=[]) (l₂:=[]) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨homv.1,hcout⟩)
    hpw evs hev
  rw [homv.1,homv.2,hcout,← hw',hchk]
end Lvm6.QK
end

-- Lvm6QKClaim.lean
section
/-!
# A Keccak claim in the circuit (CB, frozen interface)
The circuit never writes a claim's `1600` weights (season 1's WP-0: ≈ 9 k rows a layer). It keeps
what they are made of (`WRep`):
* `first rl`: leanVM's first claim, `firstWeightsF r_lane` (`weights_{64ℓ+z} = eq(r_lane, ℓ)·x^z`),
  carried by the cells of `r_lane` (the head's lane table is the gadget's business);
* `lt pos β`: the claim after a layer, `linearTransposeF (batchWF pos β)` (K0's `layerTailE2N`),
  carried by the cells of the 11 position challenges and `β`.
**`ClaimRep M o cl`**: the cells `o` represent the claim `cl` (value, `μ`, point, weights).
Frozen statements (generators as arguments, as `Lvm6QKStmt`):
* **`LayerHarStmt G`**: `G κ step q claim gate` re-executes K0's `layer6 κ step` (FORMAT6 §6.2 row 8,
  items `P18.layer κ`, lanes from `q`) on a represented claim and hands on a represented claim.
* **`TreeEndHarStmt G`**: `G κ q claim gate` re-executes `treeEnd6 (κ−4)` (row 10, `treeEndItems`) on
  a represented claim (`lt` weights, point of `κ − 3` coordinates) and hands on the end's cells.
* **`SpEndHarStmt G`**: the same for the sponge's `spongeEnd6 (h−4)` (§6.3).
-/
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
inductive WRep where
  /-- leanVM's first claim, from the lane point's cells. -/
  | first (rl:List C2)
  | lt (pos:List C2) (β:C2)
def wOf (M:Mem):WRep→List E2
  | .first rl => firstWeightsF (rl.map (ev2 M))
  | .lt pos β => linearTransposeF (batchWF (pos.map (ev2 M)) (ev2 M β))
structure ClaimC where
  value:C2
  mu:List C2
  point:List C2
  w:WRep
def ClaimRep (M:Mem) (o:ClaimC) (cl:KClaim E2):Prop :=
  ev2 M o.value=cl.value∧o.mu.map (ev2 M)=cl.mu∧o.point.map (ev2 M)=cl.point ∧
    wOf M o.w=cl.weights
def treeEndItems:List Item:=rep 8 (rnd 2 2) ++ [.E 64]
def LayerHarStmt (G:ℕ→ℕ→ℕ→ClaimC→Cell→BM ClaimC):Prop :=
  ∀ κ,5≤κ → ∀ step,step < 24 → ∀ (q:ℕ) (claim:ClaimC) (gate:Cell) (c:Ctx) (M:Mem),
    gate.val M=1→claim.point.length=κ - 4 → ∀ cl:KClaim E2,ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
          (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4 ∧ ∃ pos β,o.w = .lt pos β)
def TreeEndHarStmt (G:ℕ→ℕ→ClaimC→Cell→BM (List C2 × List C2 × List C2)):Prop :=
  ∀ κ,5≤κ → ∀ (q:ℕ) (claim:ClaimC) (gate:Cell) (c:Ctx) (M:Mem),
    gate.val M=1→claim.point.length=κ - 4→(∃ pos β,claim.w = .lt pos β∧pos.length=11) →
      ∀ cl:KClaim E2,ClaimRep M claim cl →
        HsA c M (G κ q claim gate) fun o ↦
          Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
            (fun en ↦ o.1.map (ev2 M)=en.ϱ∧o.2.1.map (ev2 M)=en.pt∧o.2.2.map (ev2 M)=en.s)
def spEndItemsMulti:List Item:=rep 8 (rnd 2 2) ++ [.E 64]
def LayerMultiHarStmt (G:ℕ→ℕ→ℕ→ClaimC→Cell→BM ClaimC):Prop :=
  ∀ κ,5≤κ → ∀ step,step < 3 → ∀ (q:ℕ) (claim:ClaimC) (gate:Cell) (c:Ctx) (M:Mem),
    gate.val M=1→claim.point.length=κ + 3 → ∀ cl:KClaim E2,ClaimRep M claim cl →
      HsA c M (G κ step q claim gate) fun o ↦
        Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
          (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ + 3 ∧ ∃ pos β,o.w = .lt pos β)
def SpEndMultiHarStmt (G:ℕ→ℕ→ClaimC→Cell→BM (List C2 × List C2 × List C2)):Prop :=
  ∀ h,5≤h → ∀ (q:ℕ) (claim:ClaimC) (gate:Cell) (c:Ctx) (M:Mem),
    gate.val M=1→claim.point.length=h + 3→(∃ pos β,claim.w = .lt pos β∧pos.length=11) →
      ∀ cl:KClaim E2,ClaimRep M claim cl →
        HsA c M (G h q claim gate) fun o ↦
          Runs M (layItems spEndItemsMulti q) (Lvm6.KB.spongeEnd6Multi h cl)
            (fun en ↦ o.1.map (ev2 M)=en.ϱ∧o.2.1.map (ev2 M)=en.pt∧o.2.2.map (ev2 M)=en.s)
end Lvm6.QK
end

-- Lvm6QKLayAlg.lean
section
/-!
# The layer's weight algebra (CB-L)
* **`batchW_eq`**: the next claim's batched weights `batchWF p β` (`p` the 11 position
  challenges) are the product weights `eq(p₀…₅, ·) ⊗ B`, `B` the 25 lane weights from `p₆…₁₀` and
  `β` (`laneWB`).
* **`firstW_eq`**: leanVM's first weights are the product weights `x^z ⊗ eq(r_lane, ·)`.
* **`dot_prod`**, **`dot_lt`**: the final check's weight `dot(eq(lp)[:1600], W)` for product
  weights (two sums) and for transposed product weights (25 lane forms of the rotated sum).
* **`iotaSF_two`**: the iota correction at `Shape.v1` is `(1 + r)·ι(rc₀, W) + r·ι(rc₁, W)`, `r`
  the segment coordinate; `prodWG_iota`: a product weight at slice `2^i − 1` of lane `0`.
-/
set_option autoImplicit false
namespace Lvm6.QK
open Lvm Lvm.E2V Lvm.Q1 Finset
open LeanVM.Protocol.KeccakGkr (Shape)
open LeanVM.Parameters (E2)
section
variable {F:Type} [Field F]
theorem eqKernelF_split11 {lp:List F} (hl:lp.length=11) {j:ℕ} (hj:j < 2048) :
    (eqKernelF lp).getD j 0=eqAtG (lp.take 6) (j % 64) * (eqKernelF (lp.drop 6)).getD (j / 64) 0:=by
  have ht:(lp.take 6).length=6:=by simp [hl]
  have hd:(lp.drop 6).length=5:=by simp [hl]
  rw [eqKernelF_getD,ite_eq_left (by rw [hl]; exact hj),eqAtG,eqKernelF_getD,eqKernelF_getD,
    ite_eq_left (by rw [ht]; exact Nat.mod_lt _ (by omega)),ite_eq_left (by rw [hd]; omega),
    ← List.take_append_drop 6 lp,eqAtF_append,List.take_append_drop,ht,eqAtF_mod (lp.take 6) j,ht]
  rfl
theorem dot_take_weighted {lp W:List F} (hl:lp.length=11) (hW:W.length=1600) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) W =
      weightedFG (eqKernelF (lp.drop 6)) (eqKernelF (lp.take 6)) W:=by
  rw [show LeanVM.Protocol.Verifier.keccakBits=W.length by rw [hW]; rfl,
    dotF_eq _ _ (by simp [eqKernelF_length,hl,hW]),List.length_take,eqKernelF_length,hl,hW]
  rw [show min 1600 (2 ^ 11)=25 * 64 from rfl,sum_range_mulB,weightedFG,sumF_map_range]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25:=Finset.mem_range.mp hl'
  rw [sumF_map_range,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64:=Finset.mem_range.mp hz
  rw [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos (by omega),← List.getD_eq_getElem?_getD,
    eqKernelF_split11 hl (by omega),show (64 * l + z) % 64=z by omega,
    show (64 * l + z) / 64=l by omega]
  unfold eqAtG
  ring
theorem dot_prod {lp:List F} (hl:lp.length=11) (C:ℕ→F) (B:List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (prodWG C B) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 * B.getD l 0) *
        sumF ((List.range 64).map fun z ↦ (eqKernelF (lp.take 6)).getD z 0 * C z):=by
  rw [dot_take_weighted hl (prodWG_length _ _),weightedFG,sumF_map_range,sumF_map_range,
    sumF_map_range,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl25:=Finset.mem_range.mp hl'
  rw [sumF_map_range,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz64:=Finset.mem_range.mp hz
  rw [prodWG_getD C B (by omega),show (64 * l + z) % 64=z by omega,
    show (64 * l + z) / 64=l by omega]
  ring
theorem dot_lt {lp:List F} (hl:lp.length=11) (a B:List F) :
    dotF ((eqKernelF lp).take LeanVM.Protocol.Verifier.keccakBits) (linearTransposeF (prodWG (eqAtG a) B)) =
      sumF ((List.range 25).map fun l ↦ (eqKernelF (lp.drop 6)).getD l 0 *
        laneFormF B (rotSumG (eqAtG (lp.take 6)) (eqAtG a)) l):=by
  rw [dot_take_weighted hl (linearTransposeF_length _),weightedFG]
  refine congrArg sumF (List.map_congr_left fun l hl' ↦ ?_)
  rw [lane_dotG _ _ _ (List.mem_range.mp hl')]
  rfl
theorem rotSum_mod (u A:ℕ→F) (s:ℕ):rotSumG u A (s % 64)=rotSumG u A s:=by
  unfold rotSumG
  refine congrArg sumF (List.map_congr_left fun z _ ↦ ?_)
  rw [Nat.add_mod_mod]
theorem along_split (j k:ℕ) :
    LeanVM.Protocol.Verifier.keccakAlong j k=64 * (keccakAlong (64 * (j / 64)) k / 64) + j % 64:=by
  rw [← keccakAlong_eqV]
  unfold keccakAlong
  simp only []
  omega
def laneWB (p:List F) (beta:F):List F :=
  (List.range 25).map fun l ↦ (eqKernelF (p.drop 6)).getD l 0 + beta *
    ((eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 4 / 64) 0 + beta *
      (eqKernelF (p.drop 6)).getD (keccakAlong (64 * l) 3 / 64) 0)
theorem next_weights {lp:List F} (hl:lp.length=11) (beta:F) :
    (List.range LeanVM.Protocol.Verifier.keccakBits).map (fun j ↦
      (eqKernelF lp).getD j 0 + beta * ((eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 4) 0 +
        beta * (eqKernelF lp).getD (LeanVM.Protocol.Verifier.keccakAlong j 3) 0)) =
    prodWG (eqAtG (lp.take 6)) (laneWB lp beta):=by
  unfold prodWG laneWB
  rw [show LeanVM.Protocol.Verifier.keccakBits=keccakBits from rfl]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj':j < 1600:=List.mem_range.mp hj
  have ha : ∀ k,k < 5→keccakAlong (64 * (j / 64)) k / 64 < 25:=by
    intro k _; unfold keccakAlong; simp only []; omega
  rw [along_split j 4,along_split j 3,eqKernelF_split11 hl (by omega),
    eqKernelF_split11 hl (by have:=ha 4 (by omega); omega),
    eqKernelF_split11 hl (by have:=ha 3 (by omega); omega),
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) % 64=j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) % 64=j % 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 4 / 64) + j % 64) / 64=keccakAlong (64 * (j / 64)) 4 / 64 by omega,
    show (64 * (keccakAlong (64 * (j / 64)) 3 / 64) + j % 64) / 64=keccakAlong (64 * (j / 64)) 3 / 64 by omega,
    List.getD_eq_getElem?_getD (l:=List.map _ _),List.getElem?_map,List.getElem?_range (by omega)]
  simp only [Option.map_some,Option.getD_some]
  ring
theorem batchW_eq {p:List F} (hp:p.length=11) (beta:F) :
    batchWF p beta=prodWG (eqAtG (p.take 6)) (laneWB p beta) :=
  next_weights hp beta
def rcAt (step seg:ℕ):UInt64:=Lvm.keccakRC.getD (12 * (seg + 1) - step - 1) 0
theorem rcAt_mem {step seg:ℕ} (hs:step < 12) (hg:seg < 2):rcAt step seg∈Lvm.keccakRC:=by
  have hlen:Lvm.keccakRC.length=24:=rfl
  unfold rcAt
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _
def rcAtB (step seg:ℕ):UInt64:=Lvm.keccakRC.getD (3 * (seg + 1) - step - 1) 0
theorem rcAtB_mem {step seg:ℕ} (hs:step < 3) (hg:seg < 8):rcAtB step seg∈Lvm.keccakRC:=by
  have hlen:Lvm.keccakRC.length=24:=rfl
  unfold rcAtB
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _
theorem iotaSB_eq (P step:ℕ) (cl:KClaim F) :
    Lvm6.KB.iotaSB P step cl =
      sumF ((List.range 8).map fun seg ↦
        (eqKernelF (cl.point.drop P)).getD seg 0 * iotaFG (rcAtB step seg) cl.weights):=rfl
theorem iotaSF_two (κ step:ℕ) (cl:KClaim F) (hκ:5≤κ) (hpt:cl.point.length=κ - 3) :
    iotaSF Shape.v1 κ step cl=(1 + cl.point.getD (κ - 4) 0) * iotaFG (rcAt step 0) cl.weights +
      cl.point.getD (κ - 4) 0 * iotaFG (rcAt step 1) cl.weights:=by
  have hd:cl.point.drop (κ - 4)=[cl.point.getD (κ - 4) 0]:=by
    rw [List.getD_eq_getElem _ _ (by omega)]
    apply List.ext_getElem (by simp [hpt]; omega)
    intro n h1 h2
    have hn:n=0:=by simp at h2; omega
    subst hn
    simp
  have e0:(eqKernelF [cl.point.getD (κ - 4) 0]).getD 0 0=1 + cl.point.getD (κ - 4) 0:=by
    simp [eqKernelF]
  have e1:(eqKernelF [cl.point.getD (κ - 4) 0]).getD 1 0=cl.point.getD (κ - 4) 0:=by
    simp [eqKernelF,List.getD_eq_getElem?_getD]
  show sumF ((List.range 2).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (12 * (segment + 1) - step - 1) 0) cl.weights)=_
  rw [hd,sumF_map_range,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [e0,e1,rcAt]
def rcAtT (step:ℕ):UInt64:=Lvm.keccakRC.getD (23 - step) 0
theorem rcAtT_mem {step:ℕ} (hs:step < 24):rcAtT step∈Lvm.keccakRC:=by
  have hlen:Lvm.keccakRC.length=24:=rfl
  unfold rcAtT
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.getElem_mem _
theorem iotaST_eq (step:ℕ) (cl:KClaim F) :
    Lvm6.K.iotaST step cl=iotaFG (rcAtT step) cl.weights:=rfl
theorem iotaSF_tape (κ step:ℕ) (cl:KClaim F) (hpt:cl.point.length=κ - 4) :
    iotaSF Shape.tape κ step cl=iotaFG (rcAtT step) cl.weights:=by
  have hd:cl.point.drop (κ - 4)=[]:=List.drop_eq_nil_of_le (by omega)
  have e0:(eqKernelF ([]:List F)).getD 0 0=1:=rfl
  show sumF ((List.range 1).map fun segment ↦
      (eqKernelF (cl.point.drop (κ - 4))).getD segment 0 *
        iotaFG (Lvm.keccakRC.getD (24 * (segment + 1) - step - 1) 0) cl.weights)=_
  rw [hd,sumF_map_range,Finset.sum_range_one]
  simp only [e0,one_mul,rcAtT,Nat.zero_add,Nat.mul_one,show 24 - step - 1=23 - step by omega]
theorem iotaPos_lt64 {i:ℕ} (hi:i < 7):iotaPos i < 64:=iotaPos_ltG hi
theorem prodWG_iota (C:ℕ→F) (B:List F) {i:ℕ} (hi:i < 7) :
    (prodWG C B).getD (iotaPos i) 0=C (iotaPos i) * B.getD 0 0:=by
  have h:=iotaPos_ltG hi
  rw [prodWG_getD C B (by omega),Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
end
/-- **leanVM's first weights are product weights** `x^z ⊗ eq(r_lane, ·)`. -/
theorem firstW_eq (rl:List E2) :
    firstWeightsF rl=prodWG (fun z ↦ (nF (2 ^ z):E2)) (eqKernelF rl):=by
  unfold firstWeightsF prodWG
  exact List.map_congr_left fun j _ ↦ mul_comm _ _
end Lvm6.QK
end
