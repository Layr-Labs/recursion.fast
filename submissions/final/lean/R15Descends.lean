-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Decoded
import Lvm6VHdr
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
open Lvm.T
open Lvm6.Node.R14 (P17T24 shV24)
open Lvm6.X.ScheduleChain
theorem descends24 (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hp : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L)
    (hpin : (H19.iface24 P17T24).pinned h) (hR : RG H19.iface24 H19.GWDc P17T24 h) :
    Inv (stageOut mem c π L).M ∧ (stageOut mem c π L).o = #[] ∧
      HeapHoldsH (stageOut mem c π L).M (pick6 (H19.iface24 P17T24) h) := by
  obtain ⟨cl, hma, hgw, htie⟩ := RG.mem_cands hR
  obtain ⟨N₀, -, h1, hs⟩ := hgw (openKeyAt_self P17T24)
  obtain ⟨fI, fO, fsz, fc, fR, fS, fN⟩ := frontIn24 prog hprog hqlen mem hm hp hq ht hB
  rw [fN cl N₀ true h1] at hs
  have hsz : 2 ^ 30 ≤ (fillSt24 mem c π L).M.size := (by decide : 2^30 ≤ mem6).trans fsz
  have hM := mach_of (extractorInput c π L).toArray F17 cells (fillSt24 mem c π L)
    fI hsz _ _ (frontHeap fc fR fS)
  obtain ⟨U, hU, hA, hW, hRep, hI', hO'⟩ := chainD _ (LvD F17) 256 bDep _ cl hma _ _ hs hM
  rw [pick6_eq_decH (cl := cl) (U := U) hpin htie ⟨hU, hA, hW⟩, stageOut_eq]
  exact finish_stack _ _ U hRep hI' (hO'.trans fO) (by rw [lvRun_size]; exact fsz)

theorem Ex_ok {S : Scheme} {c : Digest} {π : Proof} {L : Log} {x : S.Stmt} {h : List Ev}
    (hE : S.Ex (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold Scheme.Ex at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE
    cases hE
  · rw [hh] at hE
    dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE
      cases hE

theorem ex_hdr24 {prog : List UInt8 → VerifierProgram Bool} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List LeanVM.Protocol.Compile.Ev}
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen shV24) ∧ V.hdrLen shV24 ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (V.schemeP shV24 vk prog).hdr π = V.hdr6 shV24 π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen shV24 ≤ π.size
  · rw [V.hdr6, ite_eq_left hs] at hE
    refine ⟨?_, hs⟩
    dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, ite_eq_right hs] at hE
    cases hE

/-- **`hdrTape24`**: the replayed header's fields are on the tape. -/
theorem hdrTape24 {prog : List UInt8 → VerifierProgram Bool} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List LeanVM.Protocol.Compile.Ev)
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17T24 x) := by
  obtain ⟨rfl, hH⟩ := ex_hdr24 hE
  have h136 : 136 ≤ V.hdrLen shV24 := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17T24 (π.data.toList.take (V.hdrLen shV24))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)


def hdrKey24 (π : Proof) : Digest := (hdrView P17T24 (π.data.toList.take (V.hdrLen shV24))).vk

theorem hdrKey24_of_Ex {prog : List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    hdrKey24 π = vk := by
  have hok := Ex_ok hE
  obtain ⟨rfl, _⟩ := ex_hdr24 hE

  exact (hdrView_of_ok P17T24 vk c _ hok).2.2

#print axioms descends24
#print axioms hdrTape24
#print axioms hdrKey24_of_Ex
end Lvm6.X.Wide
