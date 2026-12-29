import ProjectedTerminalDates
namespace Lvm6.ProjectedTerminalStamp
open RecursionFast Lvm6.ProjectedTerminalDates Lvm6.ProjectedTerminalSpec
open Lvm6.ProjectedTerminalSnap
open Lvm6.ProjectedParser ProjectedTranscript
variable {L:Log} {pub:Public} {prev:Digest} {o:Opening} {packet:ByteArray}
variable {d:Digest} {r:CompactB.Reader}
theorem stamp (hs:SampleLog L d r o.core.samples) (h:ParsedLog L pub prev packet o) (hb : ¬ProjectedTranscript.Bad L)
    {f:Digest} {is:List (Fin L.length)}
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f) :
    ∃ j:Fin L.length,Frozen L o.core.samples.root j.val ∧
      (L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList)) ∧
      ∀ g∈is,j < g:=by
  obtain ⟨_,_,_,_,ho⟩:=h.core.stage
  obtain ⟨js,hjs,_⟩:=hs.tape
  obtain ⟨ys,_,hy⟩:=ho.path _ (terminal_history hs.size hjs)
  have hx:=history_append hy ht (by
    intro p hp
    apply List.mem_append_right
    rw [← tail_lengths o.core.suffix]
    exact List.mem_map_of_mem hp)
  have horder:=(List.pairwise_append.mp (history_before hb hx)).2.2
  cases js with
  | nil => exact False.elim hjs
  | cons j js =>
    have he:L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList):=hjs.1
    exact ⟨j,freeze hb he,he,fun g hg => horder g (List.mem_reverse.mpr hg) j
      (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_cons_self ..)))⟩
theorem draw_dates (hs:SampleLog L d r o.core.samples) (h:ParsedLog L pub prev packet o) (hb : ¬ProjectedTranscript.Bad L)
    {f:Digest} {is:List (Fin L.length)}
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f)
    (hr : ∀ (i:Fin 9) (g:Fin L.length),is[110+i.val/5]? = some g →
      Early L g.val o.core.samples.root ((ps o)[i.val]'(by simp [ps]))) :
    ∃ j g₀ g₁:Fin L.length,
      (L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList)) ∧
      is[110]? = some g₀∧is[111]? = some g₁∧Dates L o j.val g₀.val g₁.val:=by
  obtain ⟨j,hf,he,hj⟩:=stamp hs h hb ht
  obtain ⟨g₀,hg₀,hs₀⟩:=ProjectedRetro.path ht (0:Fin 9)
  obtain ⟨g₁,hg₁,hs₁⟩:=ProjectedRetro.path ht (5:Fin 9)
  change is[110]? = some g₀ at hg₀
  change is[111]? = some g₁ at hg₁
  have h₀:=List.getElem?_eq_some_iff.mp hg₀
  have h₁:=List.getElem?_eq_some_iff.mp hg₁
  have hp:history L f is.reverse:=by
    have hu:=history_append (is:=[]) (L:=L) (d:=o.core.second.carry.draw)
      (by trivial) ht (by
        intro p hmem
        apply List.mem_append_right
        rw [← tail_lengths o.core.suffix]
        exact List.mem_map_of_mem hmem)
    simpa only [List.append_nil] using hu
  have ho:is.Pairwise (· < ·):=List.pairwise_reverse.mp (history_before hb hp)
  have hlt:=List.pairwise_iff_getElem.mp ho 110 111 h₀.1 h₁.1 (by decide)
  rw [h₀.2,h₁.2] at hlt
  refine ⟨j,g₀,g₁,he,hg₀,hg₁,hf,(hj _ (List.mem_of_getElem? hg₀)).le,hlt,g₁.isLt,?_,?_,?_⟩
  · intro e hge
    rw [List.getElem?_eq_getElem g₀.isLt] at hge
    rw [← Option.some.inj hge]
    exact chain_meta hs₀
  · intro e hge
    rw [List.getElem?_eq_getElem g₁.isLt] at hge
    rw [← Option.some.inj hge]
    exact chain_meta hs₁
  · intro i
    by_cases h5:i.val < 5
    · rw [ite_eq_left h5]
      exact hr i g₀ (by rw [Nat.div_eq_of_lt h5]; exact hg₀)
    · rw [ite_eq_right h5]
      exact hr i g₁ (by rw [show i.val/5=1 by omega]; exact hg₁)
theorem dates_for (h:ParsedLog L pub prev packet o) (hb : ¬ProjectedTranscript.Bad L)
    (hr : ¬ProjectedRetro.Retro L) (hs:SampleLog L d r o.core.samples) :
    ∃ j g₀ g₁:Fin L.length,
      L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList) ∧
      Dates L o j.val g₀.val g₁.val:=by
  obtain ⟨f,is,ht,ha⟩:=h.terminal.tape
  obtain ⟨j,g₀,g₁,hj,_,_,hd⟩:=draw_dates hs h hb ht (fun i _ hg =>
    ProjectedRetro.early (i:=i) h hb ht ha hg hr)
  exact ⟨j,g₀,g₁,hj,hd⟩
end Lvm6.ProjectedTerminalStamp
