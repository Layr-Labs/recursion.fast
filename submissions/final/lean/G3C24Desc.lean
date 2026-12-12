import G3C24History
import G3R24PhaseSpec
import Lvm6XIndOk18

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir LeanVM.Parameters
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev commits)
open Lvm6.V.T24 (P17T24)
open Lvm6.V.T24N

theorem frontHeap24 {M : Mem} {h : List Ev} (hR : RowsD M h) (hS : FrontSeg M (openingHistory24 h)) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 o3 l4 rs4 sc,
      RunMid mid0 (h.drop firstOpenEvent24) rs0 o0 l1 → RunMid mid1 l1 rs1 o1 l2 → RunMid mid2 l2 rs2 o2 l3 →
      RunMid mid3 l3 rs3 o3 l4 → RunFin finD l4 rs4 sc →
      FrontHeap FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 o2 rs3 o3 rs4 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 o3 l4 rs4 sc r0 r1 r2 r3 r4
  have hd : (openingHistory24 h).drop ND = h.drop firstOpenEvent24 := by
    simp [openingHistory24, List.drop_append]
  obtain ⟨c0, c1, c2, c3, c4, i0, i1, i2, i3, s0⟩ :=
    hS rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 o3 l4 rs4 sc (hd.symm ▸ r0) r1 r2 r3 r4
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  obtain ⟨f1, -, -, f4⟩ := hrows 3 (by norm_num)
  obtain ⟨g1, -, -, g4⟩ := hrows 4 (by norm_num)
  exact ⟨rows0_bridge (by omega) a1 a3 a4,
    holdsW_rows (i := 1) (h := 18) (by omega) b1 rfl rfl b4,
    holdsW_rows (i := 2) (h := 18) (by omega) d1 rfl rfl d4,
    holdsW_rows (i := 3) (h := 15) (by omega) f1 rfl rfl f4,
    holdsW_rows (i := 4) (h := 12) (by omega) g1 rfl rfl g4,
    c0, c1, c2, c3, c4, i0, i1, i2, i3, s0⟩


theorem iface24_child : iface24 P17T24 = Whir.I6 P17 := by
  rw [iface24, openKeyAt_self, if_pos rfl, I6_P]

def descentIR24 : XIR := .seq fillIR24 (descX6 (LvD FDep) finX)

def preOut24 (mem : ℕ) (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray (descX6 (LvD FDep) finX) (fillSt24 mem c π L)

theorem descends24 (mem : ℕ) (hm : mem6 ≤ mem) {i : Hdr → Ty.TyInst6}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (scheme24 (instOfTy24 i) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Bad L)
    (hG : ExtGood24 i iface24 openingGood24 x h) :
    Inv (preOut24 mem c π L).M ∧ (preOut24 mem c π L).o = #[] ∧
      HeapHolds (preOut24 mem c π L).M (pick6 (iface24 P17T24) h) := by
  obtain ⟨hX, hR⟩ := hG
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hs⟩ := hgw openKey_P17
  obtain ⟨fI, fO, fR, fS, fN⟩ := frontIn24 mem hm hE hq ht hB
  rw [fN cl N₀ true h1] at hs
  have hsz : 2 ^ 30 ≤ (fillSt24 mem c π L).M.size := by
    simp only [fillSt24, frontSt24, size_sem, initSt, size_runPrims, Array.size_replicate, mem6] at hm ⊢
    omega
  have hM := mach_of (extractorInput c π L).toArray FDep cellsOK (fillSt24 mem c π L)
    fI hsz _ _ (frontHeap24 fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD FDep) 67 bDep _ cl hma _ _ hs hM
  obtain ⟨y1, y2, y3⟩ := finOut FDep (extractorInput c π L).toArray _ U hRep hI' (hO'.trans fO)
    (by rw [lvRun_size]; exact hsz)
  have hp : (Whir.I6 P17).pinned h := iface24_child ▸ hX.1
  have ht' : BatchTie Whir.I6 P17 cl h := by
    unfold BatchTie
    rw [iface24_child] at htie
    exact htie
  rw [iface24_child, pick6_eq_decD hp ht' ⟨hU, hA, hW⟩, preOut24, semXIR_descX6]
  exact ⟨y1, y2, y3⟩

theorem partOk_fill24 : PartOk fillIR24 2944 := by
  have h := partOk_cpsIR fillTab24
  rw [fill24_ok.2.2.2.2.2.2] at h
  exact h

theorem descOk24 : DescOk6 descentIR24 :=
  descOk6_seq partOk_fill24 (descOk6 FDep) fun t ↦ by
    have h1 := cost_desc_le FDep t
    have h2 := budgetF
    generalize lvB 0 6 191 6 = b0 at h1 h2
    generalize lvB 1 4 128 1 = b1 at h1 h2
    generalize lvB 2 4 128 1 = b2 at h1 h2
    generalize lvB 3 4 128 1 = b3 at h1 h2
    generalize lvB 4 4 128 1 = b4 at h1 h2
    generalize finCap = bf at h1 h2
    generalize descCost6 = dc at h2 ⊢
    generalize (2 : ℕ) ^ 43 = e at h2 ⊢
    generalize cost (descX6 (LvD FDep) finX) t = C at h1 ⊢
    omega

theorem sizeIR_descent24 (F : FrontA) :
    sizeIR (.seq fillIR24 (descX6 (LvD F) finX)) ≤ 2 ^ 19 := by
  have h4 : sizeIR (levelX 4 (LvD F 4)) ≤ 2 ^ 13 + 1 * 42330 + 4 := sizeIR_levelX_le (levelSz F (by norm_num))
  have h3 : sizeIR (levelX 3 (LvD F 3)) ≤ 2 ^ 13 + 1 * 42330 + 4 := sizeIR_levelX_le (levelSz F (by norm_num))
  have h2 : sizeIR (levelX 2 (LvD F 2)) ≤ 2 ^ 13 + 1 * 42330 + 4 := sizeIR_levelX_le (levelSz F (by norm_num))
  have h1 : sizeIR (levelX 1 (LvD F 1)) ≤ 2 ^ 13 + 1 * 42330 + 4 := sizeIR_levelX_le (levelSz F (by norm_num))
  have h0 : sizeIR (levelX 0 (LvD F 0)) ≤ 2 ^ 13 + 6 * 42330 + 4 := sizeIR_levelX_le (levelSz F (by norm_num))
  have hf : sizeIR finX ≤ 2 ^ 13 := by rw [finX, sizeIR_finIR]; norm_num
  have hF : sizeIR fillIR24 ≤ 2944 := by
    have hs := sizeIR_cpsIR fillTab24
    rw [fill24_ok.2.2.2.2.2.2] at hs
    exact hs
  rw [sizeIR_seq_descX6]
  generalize sizeIR fillIR24 = a at hF ⊢
  generalize sizeIR finX = b at hf ⊢
  generalize sizeIR (levelX 0 (LvD F 0)) = c0 at h0 ⊢
  generalize sizeIR (levelX 1 (LvD F 1)) = c1 at h1 ⊢
  generalize sizeIR (levelX 2 (LvD F 2)) = c2 at h2 ⊢
  generalize sizeIR (levelX 3 (LvD F 3)) = c3 at h3 ⊢
  generalize sizeIR (levelX 4 (LvD F 4)) = c4 at h4 ⊢
  omega


#print axioms descends24
#print axioms descOk24
#print axioms sizeIR_descent24

end Lvm6.X
