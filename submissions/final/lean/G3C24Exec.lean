import G3C24Out
import Lvm6XDom

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open RecursionFast.WitnessSending (decode)
open Lvm6.X.ScheduleChain

def dec24 : XIR := .seq frontIR24 (.seq descentIR24 outIR24)

def extIR24 : XIR := extIRWith pz24 dec24

def extX24 (mem : ℕ) : XProg := toProg mem mpwX extIR24

/-- The fuel declared by the frozen competition submission. -/
abbrev fuel24 (t : ℕ) : ℕ := 2 ^ 48 + 8192 * t

theorem wf_nodeOut24 : WF nodeOutIR24 :=
  ⟨wf_emit6IR _, wf_tcp6IR _ _, wf_leafStmtIR _ _, wf_leftOutIR _ _ _ leftSeg24_facts.2.1,
    wf_rightOutIR _ _ _ _⟩

theorem noLoopT_nodeOut24 : NoLoopT nodeOutIR24 :=
  ⟨by simp [emit6IR, NoLoopT], by simp [tcp6IR, tcp6Body, NoLoopT], noLoopT_leafStmtIR _ _,
    noLoopT_leftOutIR _ _ _, noLoopT_rightOutIR _ _ _ _⟩

theorem wf_outIR24 : WF outIR24 :=
  ⟨by simp +decide [readAt, WF, Prim.dst, rA, rB6], wf_nodeOut24, wf_leafOutIR _ _ _⟩

theorem noLoopT_outIR24 : NoLoopT outIR24 :=
  ⟨by simp [readAt, NoLoopT], noLoopT_nodeOut24, noLoopT_leafOutIR _ _ _⟩

theorem wf_dec24 : WF dec24 := ⟨wf_frontIR24, descOk24.wf, wf_outIR24⟩

theorem noLoopT_read24IR (i : ℕ) : NoLoopT (read24IR i) := noLoopT_readGIR ..

theorem noLoopT_reads24 : NoLoopT readsIR24 :=
  ⟨noLoopT_read24IR _, noLoopT_read24IR _, noLoopT_read24IR _, noLoopT_read24IR _, noLoopT_read24IR _⟩

theorem safe_dec24 (c : Digest) (π : Proof) (L : Log) (hs : π.size = pz24)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    Safe (extractorInput c π L).toArray (extractorInput c π L).length dec24 := by
  refine .seq (.seq ?_ (.seq ?_ (safe_of_noLoopT noLoopT_reads24)))
    (.seq (safe_of_noLoopT descOk24.noLoopT) (safe_of_noLoopT noLoopT_outIR24))
  · exact safe_idxIR4 _ _ (by rw [show pL24 = 30564 from rfl]; norm_num)
      (tape_count_le4 c π L (hs_posL hs) ht)
  · exact safe_chainIR c π L (hs_posL hs) hq ht _ _ ⟨trivial, trivial⟩ wf_sd6
      (nw_sd6 _ (by decide) (by decide) (by decide))

theorem leftSeg24_bounds : segCost leftSeg24 ≤ 10000000 ∧ segOuts leftSeg24 ≤ 1000000 ∧
    segSize leftSeg24 ≤ 50000 := by
  decide +kernel

attribute [local irreducible] leftSeg24

theorem cost_nodeOut24 (t : ℕ) : cost nodeOutIR24 t ≤ 100000000 := by
  have h := leftSeg24_bounds.1
  simp only [nodeOutIR24, nodeOutIR24At, cost, emit6IR, tcp6IR, tcp6Body, blkSteps,
    List.length_cons, List.length_nil, cost_leafStmtIR, cost_leftOutIR leftSeg24 tB24 sB24 t leftSeg24_facts.1,
    cost_rightOutIR nD colB6 stride6 sLB24 t (by simp only [nD]; norm_num),
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num [nD]
  omega

theorem outs_nodeOut24 (t : ℕ) : outs nodeOutIR24 t ≤ 2000000 := by
  have h := (outs_leftOutIR_le leftSeg24 tB24 sB24 t).trans
    (Nat.add_le_add_right leftSeg24_bounds.2.1 597)
  simp only [nodeOutIR24, nodeOutIR24At, outs, emit6IR, tcp6IR, tcp6Body, outs_leafStmtIR,
    outs_rightOutIR nD colB6 stride6 sLB24 t (by simp only [nD]; norm_num),
    toNat_toWord (show 4 < 2 ^ 64 by norm_num)]
  norm_num [nD]
  omega

theorem sizeIR_nodeOut24 : sizeIR nodeOutIR24 ≤ 62000 := by
  have h := leftSeg24_bounds.2.2
  simp only [nodeOutIR24, nodeOutIR24At, sizeIR, emit6IR, tcp6IR, tcp6Body, blkSteps,
    List.length_cons, List.length_nil, sizeIR_leafStmtIR, sizeIR_leftOutIR, rightOutIR,
    sizeIR_leafOutIR, sizeIR_outCpIR]
  norm_num
  omega

theorem cost_reads24 (t : ℕ) : cost readsIR24 t ≤ 2 ^ 38 := by
  have h (i : ℕ) (hi : i < 5) : cost (read24IR i) t =
      14 + 2 ^ ht6 i * (6572 + 6532 * (ht6 i - lv6 i) + 9 * readPad24 i + 25 * readOcc24 i) := by
    unfold read24IR
    rw [cost_readGIR _ _ _ _ _ _ _ _ t] <;> interval_cases i <;> decide
  simp only [readsIR24, cost, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  decide

theorem cost_outIR24 (t : ℕ) : cost outIR24 t ≤ 100000005 := by
  have h := cost_nodeOut24 t
  simp only [outIR24, outIRG, cost, readAt, blkSteps, List.length_cons, List.length_nil,
    cost_leafOutIR nD colB6 stride6 t (by simp only [nD]; norm_num)]
  norm_num [nD]
  omega

theorem cost_dec24 (t : ℕ) : cost dec24 t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t := by
  have hd := descOk24.cost t
  have hl := descCost6_le
  have hr := cost_reads24 t
  have ho := cost_outIR24 t
  show cost (idxIR4 bX6 pL24) t + (cost chain24 t + cost readsIR24 t + 1) + 1 +
    (cost descentIR24 t + cost outIR24 t + 1) + 1 ≤ _
  rw [cost_idxIR4, cost_chain24, cost_sd6, nch24_exact]
  generalize descCost6 = D at hd hl
  generalize cost descentIR24 t = cd at hd ⊢
  omega

theorem outs_dec24 (t : ℕ) : outs dec24 t ≤ outCap := by
  have hr (i : ℕ) : outs (read24IR i) t = 0 := by simp only [read24IR, outs_readGIR]
  have ho := outs_nodeOut24 t
  simp only [dec24, frontIR24, readsIR24, chain24, outIR24, outIRG, readAt, outs, hr, outs_idxIR4,
    outs_chainIR _ _ t _ (show outs sd6 t = 0 from rfl), descOk24.outs,
    outs_leafOutIR nD colB6 stride6 t (by simp only [nD]; norm_num), outCap]
  norm_num [nD]
  omega

theorem sizeIR_chain24 : sizeIR chain24 ≤ 60000 := by
  rw [chain24, sizeIR_chainIR, tab24_length, nch24_exact]
  have hs : sizeIR sd6 ≤ 11 := by simp only [sd6, sizeIR, blkSteps, List.length_cons, List.length_nil]; norm_num
  omega

theorem sizeIR_out24 : sizeIR outIR24 ≤ 62100 := by
  have h := sizeIR_nodeOut24
  simp only [outIR24, outIRG, readAt, sizeIR, blkSteps, List.length_cons, List.length_nil, sizeIR_leafOutIR]
  norm_num
  omega

theorem sizeIR_front24 : sizeIR frontIR24 ≤ 64000 := by
  rw [frontIR24, sizeIR_seq, sizeIR_seq, show sizeIR (idxIR4 bX6 pL24) = 294 from sizeIR_idxIR6]
  have h := sizeIR_chain24
  have hr : sizeIR readsIR24 = 2819 := by simp only [readsIR24, sizeIR, read24IR, sizeIR_readGIR]
  omega

theorem size_extX24 (mem : ℕ) : (extX24 mem).body.size ≤ progCap := by
  rw [extX24, body_size_toProg, extIR24, sizeIR_extIRWith, dec24, sizeIR_seq, sizeIR_seq]
  have hD : sizeIR descentIR24 ≤ 2 ^ 19 := sizeIR_descent24 FDep
  have hF := sizeIR_front24
  have hO := sizeIR_out24
  generalize sizeIR descentIR24 = D at hD ⊢
  generalize sizeIR frontIR24 = F at hF ⊢
  generalize sizeIR outIR24 = O at hO ⊢
  simp only [progCap]
  omega

theorem fuel_covers24 (mem : ℕ) (hm : mem ≤ 2 ^ 32) (t : ℕ) :
    mem + mpwX * t + cost extIR24 t + 8 ≤ fuel24 t := by
  rw [extIR24, cost_extIRWith]
  have h := cost_dec24 t
  simp only [mpwX, fuel24]
  omega

theorem halts24 (mem : ℕ) (hm : mem6 ≤ mem) (hm32 : mem ≤ 2 ^ 32) (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extX24 mem).run (extractorInput c π L) (fuel24 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRWith (pz := pz24) (wf_dec24)
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem + mpwX * inp.length) = s0 at h0
  generalize hI : inp.toArray = I at h4
  have h1 : Inv (semXIR I (parseIR pz24) s0).M := inv_sem I hwf.1 h0
  have hpi : rd (semXIR I (parseIR pz24) s0).M rIsSz ≠ 0 → π.size = pz24 := by
    intro h
    rw [parse_regs pz24 I s0 h0, h4] at h
    by_contra hne
    refine h (ite_eq_right fun he => hne ?_)
    have := congrArg BitVec.toNat he
    rwa [toNat_toWord (by (clear * - ha; omega)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show pz24 < 2 ^ 64 by rw [pz24_value]; decide)] at this
  have hpo : (semXIR I (parseIR pz24) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  generalize hs1 : semXIR I (parseIR pz24) s0 = s1 at h1 hpi hpo
  have hB : BoundsOk I inp.length (extIRWith pz24 (dec24)) s0 := by
    rw [extIRWith, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz24 _ _) hwf.1 _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) hwf.2.2 _ h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [ite_eq_left hz]; trivial
      · rw [ite_eq_right hz, ← hI]
        exact boundsOk_of_safe (safe_dec24 c π L (hpi hz) hq ht) (wf_dec24) _ h1
  have hrun := run_toProg (P := extIRWith pz24 (dec24)) (input := inp) (f := fuel24 inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB) (fuel_covers24 mem hm32 _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRWith pz24 (dec24)) s0 = semXIR I wIR s1 := by
      rw [extIRWith, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · have e : semXIR I (extIRWith pz24 (dec24)) s0 = semXIR I (.blk []) s1 := by
        rw [extIRWith, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hz]
      have hl : (semXIR I (extIRWith pz24 (dec24)) s0).o.toList.length = 0 := by
        rw [e]; simp [semXIR, hpo]
      rw [hl]; exact Nat.zero_le _
    · have e : semXIR I (extIRWith pz24 (dec24)) s0 = semXIR I (dec24) s1 := by
        rw [extIRWith, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hz]
      have := outs_le (I := I) inp.length (dec24) _ (wf_dec24) h1
        (boundsOk_of_safe (hI ▸ safe_dec24 c π L (hpi hz) hq ht) (wf_dec24) _ h1)
      rw [hpo, ← e] at this
      have h2 := outs_dec24 inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h2

theorem eden24_W (mem : ℕ) (hm : mem6 ≤ mem) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden mem mpwX (extIR24) c π L = decode π := by
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (mem + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIR24]
  generalize initSt (mem + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz24) := (wf_extIRWith (pz := pz24) (dec := .blk []) (by simp [WF])).1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz24 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz24 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz24) s0).o = s0.o := parse_o _ _ _
  rw [extIRWith, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz24) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [ite_eq_left hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [ite_eq_right hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [ite_eq_right hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, ite_eq_right (by rw [pz24_value]; decide)]
    rw [ite_eq_left hz]
    simp [semXIR, hpo, WitnessSending.decode, he, packBytes]


#print axioms wf_dec24
#print axioms safe_dec24
#print axioms fuel_covers24
#print axioms size_extX24
#print axioms halts24
#print axioms eden24_W

end Lvm6.X
