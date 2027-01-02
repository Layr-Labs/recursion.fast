import ExtractChild76Batch
import ExtractChild76NG
import ExtractChild76Phases
set_option autoImplicit false
namespace Packed674.ExtractChild76
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Lvm6.Inner4Ary.Whir4Ext (ε4 ε4_lt_one)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Packed674.Unified (claim0_1_append claim0_2_append L0_4 commit4
  checks formed nodeOK typedOK jointOK tied Reduction region slices claims claim_region slice_region
  extendSlice extend_multiaffine)
open Trial.Entry.Child76.Refine (weight MA_weight finishHigh reductionsHigh programHigh)
theorem tied_append {c0 : List StackClaim6} {h : List Ev} (hp : pinned4 h)
    (ht : tied c0 h) (l : List Ev) : tied c0 (h ++ l) := by
  unfold tied
  rw [claim0_1_append hp.1, claim0_2_append hp.1]
  exact ht
noncomputable def final_reduction (c0 : List StackClaim6) (t s : Reduction) (ty : List StackClaim6) :
    Spec (finishHigh (slices t s) (claims c0 t s ty))
      (fun h => (commits h).length = 1 ∧ tied c0 h ∧ formed t 12 ∧ formed s 32 ∧
        ty.length = 4 ∧ (∀ c ∈ ty, c.Multiaffine 21) ∧
        Doomed (view false (fun q => checks t (region 21 true q)))
          (fun q => (∀ c ∈ ty, c.Holds 21 q) ∧ checks s q) h)
      (fun b _ => b = false) ε4 0 0 := by
  by_cases shape : c0.length = 2 ∧ (∀ c ∈ c0, c.Multiaffine 22) ∧ formed t 12 ∧
      formed s 32 ∧ ty.length = 4 ∧ ∀ c ∈ ty, c.Multiaffine 21
  swap
  · exact Spec.dead.mono (fun _ ⟨_, ⟨hc, hm⟩, ht, hs, hn, hy, _⟩ =>
      shape ⟨by rw [hc]; rfl, hm, ht, hs, hn, hy⟩) (fun _ _ h => h) le_rfl zero_le le_rfl
  obtain ⟨n0,m0,⟨lt,nt,mt⟩,⟨ls,ns,ms⟩,ny,my⟩ := shape
  have n : (claims c0 t s ty).length = 50 := by simp [claims,n0,nt,ns,ny]
  have len : ∀ c ∈ slices t s, c.pt.length = 22 := by
    simp [slices, extendSlice, lt, ls]
  have ma : ∀ c ∈ claims c0 t s ty, c.Multiaffine 22 := by
    intro c hc
    simp only [claims, List.mem_append, List.mem_map] at hc
    rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
    · exact m0 c h
    · exact extend_multiaffine 21 true d (mt d hd)
    · exact extend_multiaffine 21 false d (hd.elim (ms d) (my d))
  refine (finish_spec _ _ rfl len ma (by rw [n]; decide)).mono ?_
    (fun _ _ h => h) le_rfl le_rfl le_rfl
  rintro h ⟨hl, ⟨hc,_⟩, _, _, _, _, hd⟩
  refine ⟨hl, ?_⟩
  rintro q hq ⟨sl, st⟩
  have initial : ∀ c ∈ c0, c.Holds 22 q := fun c hmem =>
    st c (List.mem_append_left _ (List.mem_append_left _ hmem))
  have mem : q ∈ cands4 h := ⟨hq, initial _ (by rw [hc]; simp), initial _ (by rw [hc]; simp)⟩
  have low : ∀ c ∈ s.2 ++ ty, c.Holds 21 (region 21 false q) := fun c hmem =>
    (claim_region 21 false c q).mp (st _ (List.mem_append_right _ (List.mem_map_of_mem hmem)))
  apply (view_doom _ _ _ _).mp hd q mem
  exact ⟨⟨fun c hy => low c (List.mem_append_right _ hy),
      (slice_region 21 false s.1 ls q).mp (sl _ (by simp [slices])),
      fun c hs => low c (List.mem_append_left _ hs)⟩,
    (slice_region 21 true t.1 lt q).mp (sl _ (by simp [slices])),
    fun c ht => (claim_region 21 true c q).mp (st _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem ht))))⟩
noncomputable def reductions_spec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (x y : Hdr4) (c0 : List StackClaim6) :
    Spec (reductionsHigh x y c0)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧ tied c0 h ∧ Doomed cands4 (jointOK x y) h)
      (fun b _ => b = false) ε4 0 0 := by
  refine (((tree_spec (fun q => nodeOK x (region 21 false q)) y).mono
    (fun h ⟨hl, hp, _, hd⟩ => ⟨hl,hp,(view_doom _ _ _ h).mpr hd⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h)
    (fun _ l _ ⟨_, hp, hc, _⟩ _ _ => tied_append hp hc l)).bind' fun t => ?_
  let keep := fun q => checks t (region 21 true q)
  refine (((sponge_spec keep true x (typedOK x)).mono
    (fun h ⟨⟨hl,hp,_,_,_,hd⟩,_⟩ => ⟨hl,hp,(view_doom _ _ _ h).mpr
      (Doomed.mono ((view_doom _ _ _ h).mp hd) fun _ ⟨hn,ht⟩ => ⟨ht,hn⟩)⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h ∧ formed t 12)
    (fun _ l _ ⟨⟨_,hp,lt,nt,mt,_⟩,hc⟩ _ _ => ⟨tied_append hp hc l,lt,nt,mt⟩)).bind' fun s => ?_
  refine (((typed_spec keep hSL hSP true x (checks s)).mono
    (fun _ ⟨⟨hl,hp,_,_,_,hd⟩,_⟩ => ⟨hl,hp,Doomed.mono hd fun _ ⟨ht,hs⟩ => ⟨hs,ht⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h ∧ formed t 12 ∧ formed s 32)
    (fun _ l _ ⟨⟨_,hp,ls,ns,ms,_⟩,hc,ht⟩ _ _ => ⟨tied_append hp hc l,ht,ls,ns,ms⟩)).bind' fun ty => ?_
  exact (final_reduction c0 t s ty).mono
    (fun _ ⟨⟨hl,_,ny,my,hd⟩,hc,ht,hs⟩ => ⟨hl,hc,ht,hs,ny,my,hd⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl
private noncomputable def specCase4 {α : Type} {p : VerifierProgram α}
    {Pre : List Ev → Prop} {Q : α → List Ev → Prop} (P : List Ev → Prop)
    (S₁ : Spec p (fun h => Pre h ∧ P h) Q ε4 0 0)
    (S₂ : Spec p (fun h => Pre h ∧ ¬ P h) Q ε4 0 0) :
    Spec p Pre Q ε4 0 0 :=
  (Spec.exPre (Pre := fun b h => if b then Pre h ∧ P h else Pre h ∧ ¬ P h) (fun b =>
    match b with
    | true => S₁
    | false => S₂)).mono
    (fun h hp => by classical by_cases hP : P h; exact ⟨true, hp, hP⟩; exact ⟨false, hp, hP⟩)
    (fun _ _ h => h) le_rfl (by simp) le_rfl
def recovered (x y : Hdr4) (h : List Ev) := ∃ q ∈ cands4 h, jointOK x y q
theorem recovered_append {x y : Hdr4} {h : List Ev} (hp : pinned4 h)
    (hr : recovered x y h) (l : List Ev) : recovered x y (h ++ l) := by
  unfold recovered
  rwa [cands4_append hp.1]
def descentEvidence (h : List Ev) := pinned4 h ∧ ∃ cl : StackClaim6, cl.Multiaffine 22 ∧
  (∀ q ∈ ball4 h, cl.Holds 22 q → q ∈ cands4 h) ∧ OpeningEvidence cl h
private noncomputable def finish_evidence (x y : Hdr4) (c0 : List StackClaim6)
    (t s : Reduction) (ty : List StackClaim6) :
    Spec (finishHigh (slices t s) (claims c0 t s ty))
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧ tied c0 h ∧ formed t 12 ∧
        formed s 32 ∧ ty.length = 4 ∧ (∀ c ∈ ty, c.Multiaffine 21) ∧ recovered x y h)
      (fun ok h => ok = true → recovered x y h ∧ descentEvidence h) ε4 0 0 := by
  by_cases shape : c0.length = 2 ∧ (∀ c ∈ c0, c.Multiaffine 22) ∧ formed t 12 ∧
      formed s 32 ∧ ty.length = 4 ∧ ∀ c ∈ ty, c.Multiaffine 21
  swap
  · exact Spec.dead.mono (fun _ ⟨_, _, ⟨hc, hm⟩, ht, hs, hn, hy, _⟩ =>
      shape ⟨by rw [hc]; rfl, hm, ht, hs, hn, hy⟩) (fun _ _ h => h) le_rfl zero_le le_rfl
  obtain ⟨n0,m0,⟨lt,nt,mt⟩,⟨ls,ns,ms⟩,ny,my⟩ := shape
  have n : (claims c0 t s ty).length = 50 := by simp [claims,n0,nt,ns,ny]
  have len : ∀ c ∈ slices t s, c.pt.length = 22 := by
    simp [slices, extendSlice, lt, ls]
  have ma : ∀ c ∈ claims c0 t s ty, c.Multiaffine 22 := by
    intro c hc
    simp only [claims, List.mem_append, List.mem_map] at hc
    rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
    · exact m0 c h
    · exact extend_multiaffine 21 true d (mt d hd)
    · exact extend_multiaffine 21 false d (hd.elim (ms d) (my d))
  refine (((batch_evidence 17 (by decide) _ _ rfl len ma (by rw [n]; decide)).mono
    (fun _ h => h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => pinned4 h ∧ tied c0 h ∧ recovered x y h)
    (fun _ l _ ⟨_,hp,hc,_,_,_,_,hr⟩ _ _ =>
      ⟨pinned4_append hp l, tied_append hp hc l, recovered_append hp hr l⟩)).bind' fun cl => ?_
  refine ((opening_evidence cl).mono (fun _ h => h.1.1) (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => pinned4 h ∧ cl.Multiaffine 22 ∧
      (∀ q ∈ ball4 h, cl.Holds 22 q → q ∈ cands4 h) ∧ recovered x y h)
    (fun h l _ ⟨⟨hl,hm,tie⟩,hp,⟨hc,_⟩,hr⟩ _ _ => by
      have ne : commits h ≠ [] := by intro he; rw [he] at hl; simp at hl
      refine ⟨pinned4_append hp l, hm, ?_, recovered_append hp hr l⟩
      rw [cands4_append hp.1 l, ball4_append ne l]
      intro q hq hold
      have st := (tie q hq hold).2
      have h0 : ∀ c ∈ c0, c.Holds 22 q := fun c hmem =>
        st c (List.mem_append_left _ (List.mem_append_left _ hmem))
      exact ⟨hq,h0 _ (by rw [hc]; simp), h0 _ (by rw [hc]; simp)⟩) |>.mono
    (fun _ h => h) (fun _ _ ⟨ev,hp,hm,tie,hr⟩ ok => ⟨hr,hp,cl,hm,tie,ev ok⟩)
    le_rfl le_rfl le_rfl
noncomputable def program_raw (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x y : Hdr4) :
    Spec (programHigh x y) (fun h => h = [])
      (fun ok h => ok = true → recovered x y h ∧ descentEvidence h) ε4 0 0 := by
  refine (commitSpec4 97).bind' fun c0 => ?_
  refine specCase4 (recovered x y) ?_ ?_
  · refine (((tree_spec (fun _ => False) y).mono
      (fun h ⟨⟨hl,hp,_,_⟩,_⟩ => ⟨hl,hp,(view_doom _ _ _ h).mpr (fun _ _ p => p.2)⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => tied c0 h ∧ recovered x y h)
      (fun _ l _ ⟨⟨_,hp,hc,hm⟩,hr⟩ _ _ =>
        ⟨tied_append hp ⟨hc,hm⟩ l, recovered_append hp hr l⟩)).bind' fun t => ?_
    refine (((sponge_spec (fun _ => False) true x (fun _ => False)).mono
      (fun _ ⟨⟨hl,hp,_,_,_,_⟩,_⟩ => ⟨hl,hp,fun _ _ p => p.2⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => tied c0 h ∧ formed t 12 ∧ recovered x y h)
      (fun _ l _ ⟨⟨_,hp,lt,nt,mt,_⟩,hc,hr⟩ _ _ =>
        ⟨tied_append hp hc l,⟨lt,nt,mt⟩,recovered_append hp hr l⟩)).bind' fun s => ?_
    refine (((typed_spec (fun _ => False) hSL hSP true x (fun _ => False)).mono
      (fun _ ⟨⟨hl,hp,_,_,_,_⟩,_⟩ => ⟨hl,hp,fun _ _ p => p.2⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
      (fun _ h => tied c0 h ∧ formed t 12 ∧ formed s 32 ∧ recovered x y h)
      (fun _ l _ ⟨⟨_,hp,ls,ns,ms,_⟩,hc,ht,hr⟩ _ _ =>
        ⟨tied_append hp hc l,ht,⟨ls,ns,ms⟩,recovered_append hp hr l⟩)).bind' fun ty => ?_
    exact (finish_evidence x y c0 t s ty).mono
      (fun _ ⟨⟨hl,hp,ny,my,_⟩,hc,ht,hs,hr⟩ => ⟨hl,hp,hc,ht,hs,ny,my,hr⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact (reductions_spec hSL hSP x y c0).mono
      (fun _ ⟨⟨hl,hp,hc,hm⟩,hn⟩ => ⟨hl,hp,⟨hc,hm⟩,fun q hq h => hn ⟨q,hq,h⟩⟩)
      (fun _ _ h h' => by simp [h] at h') le_rfl le_rfl le_rfl
theorem recovered_ready {x y : Hdr4} {h : List Ev} (ok : recovered x y h)
    (evidence : descentEvidence h) : Ready x y h := by
  obtain ⟨q,hq,joint⟩ := ok
  obtain ⟨pin,cl,ma,tie,N,_,_,ev⟩ := evidence
  refine ⟨q,joint,weight cl,cl.2,N,⟨rfl, MA_weight cl ma⟩,ev,?_⟩
  intro U deg agreeU weightU
  have close : dec4 U ∈ ball4 h :=
    ⟨U,(mem_tupleList _ _ _ _ _).mpr ⟨deg,agreeU⟩,rfl⟩
  exact pin.2 hq (tie _ close (hhold4 cl (commits h) U deg agreeU weightU))
noncomputable def program_spec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (x y : Hdr4) :
    Spec (programHigh x y) (fun h => h = [])
      (fun ok h => ok = true → Ready x y h) ε4 0 0 :=
  (program_raw hSL hSP x y).mono (fun _ h => h)
    (fun _ _ h ok => recovered_ready (h ok).1 (h ok).2) le_rfl le_rfl le_rfl
end Packed674.ExtractChild76
