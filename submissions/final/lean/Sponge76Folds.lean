import Child76Suffix
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)
open Lvm6.Leaf.Dep
open private Lvm6.Inner4Ary.Node.ev2_laneCN from InnerNodeOpening
variable {c : Ctx} {M : Mem}
private theorem hs_lin (a : FK) (α β : C2) :
    Hs c M (g2Lin a 0 α β) fun w =>
      ev2 M w = ev2 M α + ev2 M β * algebraMap K E2 a.toBF64 := by
  refine hs_mono (hs_g2Lin a 0 α β) fun w hw => ?_
  simp only [ev2,hw,FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_ofK,add_zero]
  rw [mul_comm]
  rfl
private theorem hs_pair (w z l h : C2) (hz : ev2 M z = 0) :
    Hs c M (if l == z then pure h else g2Mul w l h) fun v =>
      ev2 M v = ev2 M w * ev2 M l + ev2 M h := by
  split
  · rename_i eq
    rw [eq_of_beq eq,hz,mul_zero,zero_add]
    exact hs_pure rfl
  · exact hs2_mul _ _ _
theorem hs_public_fold (a : FK) {z : C2} (hz : ev2 M z = 0) :
    ∀ (j : ℕ) (rc : List RndC) (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
    ∀ (ls : List C2) (F : ℕ → E2), (∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n) →
    Hs c M (Trial.fold (some a) z z j rc ls) fun v =>
      ev2 M v = foldN (algebraMap K E2 a.toBF64) j rs F 0
  | 0, _, _, _, ls, F, hF => by
    rw [Trial.fold,foldN]
    apply hs_pure
    have := hF 0 (by decide)
    cases ls <;> exact this
  | j+1, rc, rs, hrep, ls, F, hF => by
    obtain ⟨ha,hb,ht⟩ := rnds_head hz hrep
    rw [Trial.fold]
    refine hs_bind (hs_lin a _ _) fun w hw => hs_bind (hs2_mapB _
      (fun u => ev2 M w * F (2*u) + F (2*u+1)) _
      fun u hu => hs_mono (hs_pair _ _ _ _ hz) fun r hr => ?_)
      fun next hnext => hs_mono (hs_public_fold a hz j rc.tail rs.tail ht next
        (fun u => ev2 M w * F (2*u) + F (2*u+1)) fun n hn => ?_) fun r hr => ?_
    · have := List.mem_range.mp hu
      rw [hr,hF (2*u) (by rw [pow_succ]; omega),hF (2*u+1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hnext hz,Lvm6.QC.getD_range_map _ _ hn]
    · rw [hr,foldN,hw,ha,hb]
      exact congrArg (fun G => foldN _ j rs.tail G 0) (funext fun u => add_comm _ _)
private theorem first_lanes {z : C2} (hz : ev2 M z = 0) (r : List (Option ℕ))
    (i : ℕ) (hi : i < 2 ^ 7) :
    ev2 M ((Trial.lanes z r).getD i z) = Ladder.lane (r.map (lw M)) i := by
  have bound : i < 128 := hi
  rw [Trial.lanes,Lvm6.QC.getD_range_map _ _ bound,Ladder.lane]
  simp only [decide_eq_true bound,Bool.true_and,decide_eq_true_eq]
  split_ifs <;> try exact hz
  all_goals rw [Lvm6.Inner4Ary.Node.ev2_laneCN (kv_re_zero hz),lane4KContig]
  all_goals split <;> first | rfl | omega
private theorem last_lanes {z : C2} (hz : ev2 M z = 0) (r : List (Option ℕ))
    (i : ℕ) (hi : i < 2 ^ 6) :
    ev2 M ((lanesC false z.re 6 r).getD i z) = lane4E2 (r.map (lw M)) i := by
  rw [lanesC,Lvm6.QC.getD_range_map _ _ hi,ev2_laneC (kv_re_zero hz)]
  rfl
private theorem hs_positions {h t : ℕ} (hh : h ≤ 64) (pa : Array ℕ) (ps : Fin t → Fin (2^h))
    (hp : pa.toList = List.ofFn fun i => (ps i : ℕ))
    (f : ℕ → BM C2) (F : Fin t → E2)
    (step : ∀ i : Fin t, algebraMap K E2 (kOf pa[i.val]!).toBF64 = Whir.domE h hh (ps i) →
      Hs c M (f i.val) fun v => ev2 M v = F i) :
    Hs c M (mapB f (List.range pa.size)) fun vs => vs.map (ev2 M) = List.ofFn F := by
  have size : pa.size = t := by simpa using congrArg List.length hp
  let G (j : ℕ) := if hj : j < t then F ⟨j,hj⟩ else 0
  have table : List.ofFn F = (List.range pa.size).map G := by
    apply List.ext_getElem (by simp [size])
    intro j hj _
    have lt : j < t := by simpa using hj
    simp [G,lt]
  rw [table]
  refine hs2_mapB f G _ fun j hj => ?_
  have idx := List.mem_range.mp hj
  have lt : j < t := by omega
  rw [show G j = F ⟨j,lt⟩ by simp [G,lt]]
  apply step ⟨j,lt⟩
  have pos : pa[j]! = (ps ⟨j,lt⟩ : ℕ) := by
    have e := congrArg (fun l => l[j]?) hp
    simp [idx,lt] at e
    rw [getElem!_pos pa j idx]
    exact e
  dsimp only
  rw [pos,domE_apply]
  exact congrArg (algebraMap K E2) (V.toBF64_kOfNat _)
private theorem selected {t : ℕ} (M : Mem) (rows : List (List (Option ℕ))) (i : Fin t) :
    Whir.rowAt (rowsOf M rows) i = (rows.getD i.val []).map (lw M) := by
  rw [Whir.rowAt,QC.rowsOf,show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl,
    List.getD_map]
theorem publicFinal_ok : FinalCheck := by
  intro c M rc rs hrep pb ps hp rows g _
  unfold finalFold
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz =>
    hs_positions (by decide) pb ps hp _ _ fun i hi => ?_)
  refine hs_mono (hs_public_fold _ (ev2_zero hz) 6 rc rs hrep _ _
    (last_lanes (ev2_zero hz) (rows.getD i.val []))) fun v hv => ?_
  rw [hv,hi,fv4KStd,selected,foldRowE_nat _ 6 rs (lane4E2 _),bitsToNat_lane0]
theorem publicVals_ok : ValuesCheck := by
  intro c M rc rs hrep pa ps hp hi rows g _ heval
  unfold Trial.publicVals
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz => hs_bind
    (hs_positions (by decide) pa ps hp _
      (vals4KStd Ladder.lane 22 7 15 (by decide) rs (hi.map (ev2 M)) ps (rowsOf M rows))
      fun i hpos => ?_) fun vs hvs => hs_pure hvs)
  refine hs_bind (hs_public_fold _ (ev2_zero hz) 7 rc rs hrep _ _
    (first_lanes (ev2_zero hz) (rows.getD i.val []))) fun v hv =>
    hs_mono (hs2_add _ _) fun o ho => ?_
  rw [ho,hv,hpos,heval i,vals4KStd,selected,foldRowE_nat _ 7 rs (Ladder.lane _),
    bitsToNat_lane0,CharTwo.sub_eq_add]
end Trial.Entry.Child76.Refine
