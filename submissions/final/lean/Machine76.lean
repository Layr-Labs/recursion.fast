import PrivateSubmission
namespace Packed674.PublicMachine
open Packed674.Machine
open Lvm6 Lvm6.CombinedCert Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.Inner4Ary.XDesc (DecOk4)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
def checkLength : XIR :=
  .seq (readAt 80 4) (.blk [.const 81 (toWord 161872), .op .eq 80 80 81])
theorem check_wf : WF checkLength := by simp +decide [checkLength,readAt,WF,rA]
theorem check_sem (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (hπ : π.size < 2^64) :
    rd (semXIR (extractorInput c π L).toArray checkLength s).M 80 ≠ 0 ↔ π.size = 161872 := by
  have hm := hs.1
  simp only [regs] at hm
  have ht : toWord π.size = toWord 161872 ↔ π.size = 161872 := by
    constructor
    · intro h
      simpa only [toNat_toWord hπ, toNat_toWord (by decide : 161872 < 2^64)] using congrArg BitVec.toNat h
    · intro h; rw [h]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
    [checkLength,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,
     BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,XOp.eval,getD_toArray,tape_getD4,ht]
  split <;> simp_all
def combined (child : XIR) : XIR := .seq checkLength (.ite 80 child JointInner.View.decoder)
structure ChildOk (child : XIR) : Prop where
  wf : WF child
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size = 161872 →
    (∀ e ∈ L, e.1.size < 2 ^ 64) → (extractorInput c π L).length ≤ 2 ^ 64 →
    Inv s.M → XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length child s
  cost : ∀ t, Lvm.X.cost child t + 22 ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 8000 * t
  outs : ∀ t, Lvm.X.outs child t ≤ outCap
variable (child : XIR)
private theorem price (t c a b d f e g : Nat)
    (hc : c + 22 ≤ 2^48 - 2^36 - 1000 + 8000*t) (ha : a ≤ 11000)
    (hb : b ≤ 2^47 + 6000*t) (hd : d ≤ 2^47 + 6000*t)
    (hf : f ≤ 2^47 + 6000*t) (he : e ≤ 20) (hg : g ≤ 20) :
    e + (max c (g + (max (a + (max b d + 1) + 1) f + 1) + 1) + 1) + 1 ≤
      2^48 - 2^36 - 1000 + 8000*t := by omega
theorem combined_ok (good : ChildOk child) : DecOk4 (combined child) where
  wf := ⟨check_wf,good.wf,JointInner.View.decoder_ok.wf⟩
  bounds c π L s hπ hq ht hs hm := by
    let I := (extractorInput c π L).toArray
    let z := semXIR I checkLength s
    have hz : Inv z.M := inv_sem _ check_wf hs
    have hz' : z.M.size = s.M.size := size_sem ..
    rw [combined,boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_of_noLoopT (by simp [checkLength,readAt,NoLoopT])) check_wf s hs,?_⟩
    rw [boundsOk_ite]
    split
    · exact JointInner.View.decoder_ok.bounds c π L z hπ hq ht hz (by rw [hz']; exact hm)
    next yes =>
      have sz := (check_sem c π L s hs hπ).mp yes
      exact good.bounds c π L z sz hq ht hz (by rw [hz']; exact hm)
  cost t := by
    have hc := good.cost t
    have a := JointInner.View.selector_cost t
    have b := JointInner.View.upper true t
    have d := JointInner.View.upper false t
    have f := JointInner.View.ordinary_cost t
    have e : cost checkLength t ≤ 20 := by
      simp +decide [checkLength,readAt,cost,blkSteps]
    have g : cost JointInner.View.checkLength t ≤ 20 := by
      simp +decide [JointInner.View.checkLength,readAt,cost,blkSteps]
    simp only [combined,JointInner.View.decoder,JointInner.View.projections,cost]
    exact price t _ _ _ _ _ _ _ hc a b d f e g
  outs t := by
    have h : outs checkLength t = 0 := by simp [checkLength,readAt,outs]
    have o := JointInner.View.decoder_ok.outs t
    simp only [combined,outs,h,zero_add]
    exact max_le (good.outs t) o
variable (terminal : XIR)
def machine : XProg := toProg XB.mem6B mpwX (program terminal (combined child))
private theorem count (g u v : XIR) (hg : sizeIR g = 7) (hv : sizeIR v = 434900) :
    (toProg XB.mem6B mpwX (program terminal (.seq g (.ite 80 u v)))).body.size =
      sizeIR terminal + sizeIR u + 434993 := by
  simp only [toProg,size_compile,program,sizeIR]
  have h : blkSteps initPs.length + sizeIR parseFinalIR + sizeIR wIR = 80 := by decide +kernel
  omega
theorem program_words :
    (machine child terminal).body.size = sizeIR terminal + sizeIR child + 434993 :=
  count terminal checkLength child JointInner.View.decoder (by decide) JointInner.View.decoder_size_exact
def E (outside : Digest → Proof → Log → Option Wit) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if InDomFinal c π L then Eden XB.mem6B mpwX (program terminal (combined child)) c π L
  else outside c π L
open scoped NNReal
def fuel76 (t : ℕ) : ℕ := 281474976710656 + 10240 * t
noncomputable def declared76 : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 281474976710656 + 10240 * t
def submissionOf76 (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Submission :=
  { submissionOf VS EX extX with fuel := fuel76 }
structure TerminalOk76 (dec : XIR) : Prop where
  wf : WF dec
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length dec s
  cost : ∀ t, cost dec t ≤ 2 ^ 48 - 2 ^ 36 - 1000 + 10000 * t
  outs : ∀ t, outs dec t ≤ outCap
variable (good : ChildOk child) (ok : TerminalOk76 terminal)
include good ok in
theorem fuel_bound (t : ℕ) :
    XB.mem6B + mpwX * t + Lvm.X.cost (program terminal (combined child)) t + 8 ≤ fuel76 t := by
  have hB := ok.cost t
  have h4 := (combined_ok child good).cost t
  have hp := cost_parseFinalIR t
  have hw := cost_wIR t
  have h48 : (2 : ℕ) ^ 48 - 2 ^ 36 - 1000 = 281406257232920 := by norm_num
  rw [h48] at hB h4
  simp only [program, Lvm.X.cost, hw, XB.mem6B, mpwX, fuel76]
  generalize Lvm.X.cost parseFinalIR t = cp at hp ⊢
  generalize Lvm.X.cost terminal t = cB at hB ⊢
  generalize Lvm.X.cost (combined child) t = c4 at h4 ⊢
  omega
include good ok in
theorem halts (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (machine child terminal).run (extractorInput c π L) (fuel76 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  have hπ64 : π.size < 2 ^ 64 := lt_of_le_of_lt hπ (by unfold outCap; decide)
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have hwf := wf_program ok.wf (combined_ok child good).wf
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hsz0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := size_initSt _
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  generalize hs0 : initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hsz0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ (extractorInput c π L).length := tape_length c π L
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have hsz1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).M.size =
      XB.mem6B + mpwX * (extractorInput c π L).length := (size_sem ..).trans hsz0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  obtain ⟨hfK, hfB, hfSz⟩ := parseFinalIR_flags c π L hπ64 s0 h0
  generalize hs1 : semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 hsz1 ho1 hfK hfB hfSz
  have hB : BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (program terminal (combined child)) s0 := by
    rw [program, boundsOk_seq]
    refine ⟨boundsOk_of_noLoopT' noLoopT_parseFinalIR _, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [ite_eq_left hk]
      exact boundsOk_of_safe (safe_wIR hπ64 h4 (by omega)) wf_wIR s1 h1
    · rw [ite_eq_right hk, boundsOk_ite]
      by_cases hb : rd s1.M rIsB = 0
      · rw [ite_eq_left hb]
        exact (combined_ok child good).bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm)
      · rw [ite_eq_right hb]
        exact ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm)
  have hrun := run_toProg (mem := XB.mem6B) (mpw := mpwX)
    (P := program terminal (combined child))
    (input := extractorInput c π L) (f := fuel76 (extractorInput c π L).length)
    hreg hwf (by rw [hs0]; exact hB) (fuel_bound child terminal good ok (extractorInput c π L).length)
  rw [hs0] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR (extractorInput c π L).toArray (program terminal (combined child)) s0 =
        semXIR (extractorInput c π L).toArray wIR s1 := by
      rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_left hk]
    have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ64]
    have hl := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem _ s1 h1 (by rw [hw]; omega)))
    simp only [ho1, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at hl
    rw [hl]; unfold outCap at hπ ⊢; omega
  · by_cases hb : rd s1.M rIsB = 0
    · have e : semXIR (extractorInput c π L).toArray (program terminal (combined child)) s0 =
          semXIR (extractorInput c π L).toArray (combined child) s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_left hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length (combined child) s1
        (combined_ok child good).wf h1 ((combined_ok child good).bounds c π L s1 hπ64 hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans ((combined_ok child good).outs (extractorInput c π L).length)
    · have e : semXIR (extractorInput c π L).toArray (program terminal (combined child)) s0 =
          semXIR (extractorInput c π L).toArray terminal s1 := by
        rw [program, semXIR_seq, hs1, semXIR_ite, ite_eq_right hk, semXIR_ite, ite_eq_right hb]
      have ho := outs_le (I := (extractorInput c π L).toArray) (extractorInput c π L).length
        terminal s1 ok.wf h1
        (ok.bounds c π L s1 hπ hq ht h1 (le_of_eq hsz1.symm))
      rw [ho1, ← e] at ho
      simp only [Array.size_empty, Nat.zero_add] at ho
      rw [Array.length_toList]
      exact ho.trans (ok.outs (extractorInput c π L).length)
include good ok in
theorem computes (outside : Digest → Proof → Log → Option Wit) : Computes (machine child terminal) (E child terminal outside) fuel76 := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := halts child terminal good ok c π L h1 h2 h3
  have hwf := wf_program ok.wf (combined_ok child good).wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, XB.mem6B]; decide) hwf ho
  rw [E,ite_eq_left ⟨h1,h2,h3⟩,Eden,← hd]
attribute [local irreducible] combined JointInner.View.decoder semXIR initStFinal checkLength
theorem witness_den (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden XB.mem6B mpwX (Packed674.Machine.program terminal (combined child)) c π L = RecursionFast.WitnessSending.decode π := by
  have hreg : regs ≤ XB.mem6B := by simp only [regs, XB.mem6B]; decide
  have h0 : Inv (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have ho0 : (initSt (XB.mem6B + mpwX * (extractorInput c π L).length)).o = #[] := initSt_o _
  rw [Eden, den]
  generalize initSt (XB.mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 ho0
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 hπ]
  have h1 : Inv (semXIR (extractorInput c π L).toArray parseFinalIR s0).M := inv_sem _ wf_parseFinalIR h0
  have ho1 : (semXIR (extractorInput c π L).toArray parseFinalIR s0).o = #[] :=
    (parseFinalIR_o _ s0).trans ho0
  have hfK := (parseFinalIR_flags c π L hπ s0 h0).1
  rw [Packed674.Machine.program, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray parseFinalIR s0 = s1 at h1 ho1 hfK
  have hk0 : rd s1.M rIsK = 0 := by
    by_contra hne
    have hs := hfK.mp hne
    rw [hW] at hs; cases hs
  rw [ite_eq_left hk0, wIR_sem _ s1 h1 (by rw [hw]; omega), ho1, hw, WitnessSending.decode]
  congr 1
  refine List.ext_getElem (by
    simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
    rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
  simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
  exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
theorem legacy_den {base : SProg} {vk c : Digest} {π : Proof} {L : Log} (hd : InDomFinal c π L)
    (hs : isS π = true) (hb : Cert.isB π = false) (pos : 0 < π.size)
    (accept : ∀ s : St, Inv s.M → s.o = #[] →
      XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
      π.size ≠ 161872 ∧
      ∃ w, decodeWit (semXIR (extractorInput c π L).toArray JointInner.View.decoder s).o.toList =
        some w ∧ Rel (accV base vk) c w) :
    ∃ w, Eden XB.mem6B mpwX (Packed674.Machine.program terminal (combined child)) c π L = some w ∧
      Rel (accV base vk) c w := by
  have small : π.size < 2^64 := lt_of_le_of_lt hd.1 (by unfold outCap; decide)
  let inp := extractorInput c π L
  let s := initStFinal inp
  have inv : Inv s.M := initStFinal_inv inp
  let z := semXIR inp.toArray checkLength s
  have mem : z.M.size = XB.mem6B + mpwX * inp.length := (size_sem ..).trans (initStFinal_size inp)
  have empty : z.o = #[] := (sem_o inp.toArray checkLength s (by unfold checkLength; decide)).trans (initStFinal_o inp)
  obtain ⟨ne,w,hw,hr⟩ := accept z (inv_sem _ check_wf inv) empty mem.symm.le
  have zero := not_ne_iff.mp (mt (check_sem c π L s inv small).mp ne)
  refine ⟨w,?_,hr⟩
  rw [branch_den terminal (combined child) hs hb pos small, ite_eq_right Bool.false_ne_true,
    combined, semXIR_seq, semXIR_ite, ite_eq_left zero]
  unfold z s inp at hw
  exact hw
end Packed674.PublicMachine
