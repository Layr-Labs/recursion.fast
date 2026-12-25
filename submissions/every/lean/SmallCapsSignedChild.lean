import SmallCapsV
import SmallCapsRawSize

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Lvm6.Node Lvm.T

def layeredVS (Φ : Phases) : SProg := fun vk c =>
  runSmallCaps (toV P17) (F6 Φ P17 vk) vk c

noncomputable def layeredChild (ws : List Word) (σ : Sig) : Signed :=
  ⟨encodeFallback (reassemble6 P6 (semanticTrace ws)) (semanticTrace ws), physicalTrace ws, σ⟩

theorem signedQueryCap :
    signedPlan.all (fun e => decide (e.len ≤ queryCap)) = true := by
  decide +kernel

theorem physicalSize (ws : List Word) : (physicalTrace ws).length = 3217 := by
  rw [physicalTrace, decode6_length, signedCount]

theorem semanticSize (ws : List Word) : (semanticTrace ws).length = 3217 := by
  rw [semanticTrace, Multiproof.Plan.toCanonical_length, rawCount]

theorem cappedPhysical {ws : List Word} (size : hashedLen6 signedPlan ≤ 8*ws.length) :
    ∀ e ∈ physicalTrace ws, e.1.size ≤ queryCap := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hp : i < signedPlan.length := by rwa [physicalSize, ← signedCount] at hi
  have query : qOf (physicalTrace ws) i = (getElem (physicalTrace ws) i hi).1 := by
    rw [qOf, List.getD_eq_getElem _ dflt hi]
  have qSize := qOf_size6 signedPlan ws hp (hB6 size hp)
  change (qOf (physicalTrace ws) i).size = _ at qSize
  have mem : (signedPlan.getD i default) ∈ signedPlan := by
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have qcap := of_decide_eq_true (List.all_eq_true.mp signedQueryCap _ mem)
  exact (congrArg ByteArray.size query).symm ▸ qSize.le.trans qcap

theorem fallback_isS {π : Proof} {tr : Trace} (hS : isS π = true) (size : π.size = rawBytes) :
    isS (encodeFallback π tr) = true := by
  unfold isS at hS ⊢
  rw [data_getD] at hS ⊢
  rw [encodeFallback, bl_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by
      rw [← size_bl, size]
      decide), ← List.getD_eq_getElem?_getD]
  exact hS

def childFromPhysical (tr : Trace) (σ : Sig) : Signed :=
  let canonical := canonicalOrder tr
  ⟨encodeFallback (reassemble6 P6 canonical) canonical, tr, σ⟩

theorem childFromPhysical_eq (ws : List Word) (σ : Sig) :
    childFromPhysical (physicalTrace ws) σ = layeredChild ws σ := by
  unfold childFromPhysical layeredChild
  rw [canonicalOrder_semantic]

end Multiproof.SmallCaps
