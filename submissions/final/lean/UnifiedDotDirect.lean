import SparseProducts
import SparsePhi
import UnifiedDotLookup

namespace Packed674.Unified.Terminal.Matrix
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

private theorem split_table (r : List FE2) (n i j : Nat)
    (hn : n ≤ r.length) (hi : i < 2^n) (hj : j < 2^(r.length-n)) :
    eqAtF r (i+2^n*j) =
      (eqKernelAFB (r.take n)).getD i 0 * (eqKernelAFB (r.drop n)).getD j 0 := by
  rw [← eq_ysplit r n _ hn,eqKernelAFB_eq,eqKernelAFB_eq,eqKernelAF_getD,eqKernelAF_getD,
      ite_eq_left (by simp [hn,hi]),ite_eq_left (by simpa using hj),
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hi,zero_add]

def Cache.plainOnly (m : Cache) :=
  ({ m.plain with gk := #[] } : PT).ents.isEmpty && m.even.ents.isEmpty && m.odd.ents.isEmpty

private theorem loneGK (p : PT) (h : p.gk.size = 1) (hok : p.okB = true)
    (he : ({p with gk := #[]} : PT).ents = []) :
    p.ents = (p.gk.getD 0 default).ents ∧ (p.gk.getD 0 default).okB = true := by
  have hlist : ∃ g, p.gk.toList = [g] := by
    have ht : p.gk.toList.length = 1 := by simpa using h
    generalize p.gk.toList = xs at ht ⊢
    cases xs with
    | nil => simp at ht
    | cons g t => simp at ht; exact ⟨g,by rw [ht]⟩
  obtain ⟨g,hg⟩ := hlist
  have heq : p.gk.getD 0 default = g := by
    rw [Array.getD_eq_getD_getElem?,← Array.getElem?_toList,hg]
    rfl
  simp only [PT.ents,PT.kents,List.append_eq_nil_iff] at he
  simp only [PT.okB,PT.kok,Bool.and_eq_true,hg,List.all_cons,List.all_nil] at hok
  rw [heq]
  refine ⟨?_,hok.2.1.2.1⟩
  obtain ⟨⟨⟨ha,⟨⟨⟨hb,hc⟩,_⟩,hd⟩⟩,he⟩,hf⟩ := he
  simp [PT.ents,PT.kents,hg,ha,hb,hc,hd,he,hf]

/-- The high equality kernels must be data before the gathered row and
    group loops start. A partially applied builder can otherwise recompute
    the whole kernel for each index. Keep the point for out-of-range reads. -/
private def highTable (r : List FE2) : List FE2 × Array FE2 :=
  let p := r.drop 11
  (p, eqKernelAFB p)

/-- The unified terminal matrix has only a plain gathered block. Build just
    its two high kernels and four low/middle kernels, with no twin tables. -/
def directGK (g : GK) (plan : GK2L) (bank : Products.Bank plan.grpMid) (f : Nat → FE2) (m b : List FE2) :=
  let x := m.take 11
  let y := b.take 11
  let x7 := eqKernelAFB (x.take 7)
  let lo := mkWLo (prepareGather 128 (fun i => x7.getD i 0)) (eqKernelAFB (y.take 6))
  let mid := mkWMidP (eqKernelAFB (x.drop 7)) (eqKernelAFB (y.drop 6))
  let mx := highTable m
  let bys := highTable b
  Products.evaluate g plan bank f (cubeAt mx.1 mx.2) (cubeAt bys.1 bys.2) mid
    (buildLoVals lo plan.loPats)

theorem directGK_eq (g : GK) (plan : GK2L) (bank : Products.Bank plan.grpMid) (f : Nat → FE2) (m b : List FE2)
    (hm : m.length = 20) (hb : b.length = 21) (hg : g.okB = true) (hl : g.l = 11)
    (hp : gk2lOk g plan = true) :
    directGK g plan bank f m b = (g.ents.map (qv f (eqAtF m) (eqAtF b))).sum := by
  let x := m.take 11
  let y := b.take 11
  have hx : x.length = 11 := by simp [x,hm]
  have hy : y.length = 11 := by simp [y,hb]
  have H := evalGK2LWithTables_eq g plan hp f (eqAtF x) (eqAtF (m.drop 11))
    (eqAtF y) (eqAtF (b.drop 11)) (eqKernelAFB (x.take 7)) (eqKernelAFB (x.drop 7))
    (eqKernelAFB (y.take 6)) (eqKernelAFB (y.drop 6))
    (fun i j hi hj => split_table x 7 i j (by omega) hi (by rw [hx]; exact hj))
    (fun i j hi hj => split_table y 6 i j (by omega) hi (by rw [hy]; exact hj))
  rw [g.valW_eq hg f m b hm hb _ _ _ _ (by intro; rw [hl]) (by intro; rw [hl])
    (fun _ _ => rfl) (fun _ => rfl)] at H
  have hh (r : List FE2) : cubeAt r (eqKernelAFB r) = eqAtF r := by
    rw [eqKernelAFB_eq,← kerF_eq]
    exact funext (cubeAt_ker r)
  simp only [directGK,Products.evaluate_eq,highTable,hh,buildLoVals_eq]
  exact H

def Cache.direct (m : Cache) (bank : Products.Bank m.plan.grpMid) (γ : FE2) (p : List FE2) :=
  if p.length = 41 ∧ m.plainOnly = true then
    let at4 : Array FE2 := #[1, γ, γ * γ, γ * γ]
    directGK (m.plain.gk.getD 0 default) m.plan bank (fun i => at4.getD (i%4) 0)
      (p.take 20) (p.drop 20)
  else m.oneLookup γ p

theorem Cache.direct_eq (m : Cache) (bank : Products.Bank m.plan.grpMid) {q : Program} {lay : Lay} (ok : m.checked q lay = true)
    (γ : FE2) (p : List FE2) : m.direct bank γ p = m.oneLookup γ p := by
  rw [direct]
  split
  next h =>
    obtain ⟨hp,hempty⟩ := h
    simp only [plainOnly,Bool.and_eq_true,List.isEmpty_iff] at hempty
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_,he⟩,ho⟩,hv⟩,hs⟩,hl⟩,hg⟩,ht⟩ := ok
    obtain ⟨hents,hok⟩ := loneGK m.plain hs hv hempty.1.1
    have hsums := fun f => evalPaired2LFaSharedWithKs_eq_sum m.plain m.plan m.even m.evenPlan
      m.odd [] m.keys f p hp hv hs hl hg he ht ho (by simp)
    simp only [oneLookup_eq,onePass,hp,↓reduceIte,withSelector,hsums,hents,
      hempty.1.2,hempty.2,List.flatMap_nil,List.map_nil,List.sum_nil,add_zero]
    exact directGK_eq _ _ bank _ _ _ (by simp [hp]) (by simp [hp]) hok hl hg
  · rfl

end Packed674.Unified.Terminal.Matrix

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm.Typed Lvm.Loop
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast
open Lvm6.PhB Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
attribute [local irreducible] liveCache liveLay program liveOk

def localCache : Matrix.Cache :=
  { liveCache with plan := Locality.arrange liveCache.plan }

theorem localCache_eq : localCache = liveCache := by
  simp [localCache,Locality.arrange_eq]

def productBank := Products.prepare localCache.plan.grpMid

def wireDirect : VF Wire.FastResult :=
  VF.bind fZero fun z =>
  VF.bind (fWireSumQ2BB z.2) fun w =>
  VF.pure ⟨w.2.1.1, w.2.2, localCache.direct productBank w.1 (z.1 ++ w.2.1.1), w.2.1.2⟩

theorem wireDirect_eq (h : liveOk = true) : wireDirect = wireLookup := by
  have hc := (live_sound h).2.2.2
  rw [← localCache_eq] at hc
  simp only [wireDirect,Matrix.Cache.direct_eq localCache productBank hc]
  simp only [wireLookup,localCache_eq]

def captureDirect (x : Hdr) : VF Captured :=
  VF.bind fSpongeBodyBB fun sp =>
  VF.bind wireDirect fun o =>
  VF.bind (fAccProgBothPair TwinRuns.paired
    (x.accIn.1.map FE2.ofE2, FE2.ofE2 x.accIn.2)) fun _ =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) (VF.pure ⟨sp,o,μ,ts,ds⟩)

def observedDirect (x : Hdr) : VF (FE2 × Dot7) :=
  VF.guard liveOk <| VF.bind (captureDirect x) fun a => VF.pure (a.outputs x)

theorem observedDirect_eq (x : Hdr) : observedDirect x = observed x := by
  rw [← observedLookup_eq]
  by_cases h : liveOk = true
  · simp only [observedDirect,observedLookup,captureDirect,captureLookup,TwinRuns.paired_eq,wireDirect_eq h]
  · funext π tr
    simp [observedDirect,observedLookup,VF.guard,h]

end Packed674.Unified.Terminal.Grid
