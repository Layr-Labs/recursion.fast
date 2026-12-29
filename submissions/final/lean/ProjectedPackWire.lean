import ProjectedPackLinear
import ProjectedPin
import HPQ2Core
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset
noncomputable section
set_option maxHeartbeats 900000
theorem point_H (v:Fin (2^32)):Subfield32.point v.val∈H:=by
  rw [mem_H,frob,iterateFrobenius_def]
  exact PQFields.point_pow32 v.isLt
def short:Fin (2^32) ≃ H :=
  Equiv.ofBijective (fun v => ⟨Subfield32.point v.val,point_H v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext (Subfield32.point_injOn
        (lt_of_lt_of_le a.isLt (by decide:2^32≤2^64))
        (lt_of_lt_of_le b.isLt (by decide:2^32≤2^64)) (congrArg Subtype.val h)),
        by rw [Fintype.card_fin,card_H]⟩)
theorem embed_B32 (x:H):embed x∈PQFields.B32:=by
  rw [PQFields.mem_B32]
  change (algebraMap K E2 (x:K)) ^ 2 ^ 32=algebraMap K E2 (x:K)
  rw [← map_pow]
  exact congrArg (algebraMap K E2) (by
    have hx:=mem_H.mp x.property
    rw [frob,iterateFrobenius_def] at hx
    exact hx)
def scalarEquiv:H ≃+* PQFields.B32 :=
  RingEquiv.ofBijective (embed.codRestrict PQFields.B32 embed_B32)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => embed.injective (congrArg Subtype.val h),card_H.trans PQFields.card_B32.symm⟩)
namespace Wire
theorem valid_row (p:Wire):legal p.row:=by
  constructor
  · intro s hs
    unfold live at hs
    unfold row
    split_ifs <;> first | rfl | omega
  · exact point_H p.narrow
theorem valid (p:Wire):admissible p.packed:=legal_admissible p.valid_row
@[simp] theorem scatter_packed (p:Wire):scatter p.packed=p.row :=
  legal_roundtrip p.valid_row
@[simp] theorem expand_compact (p:Wire):expand p.compact=p.packed :=
  expand_compress p.valid
theorem packed_injective:Function.Injective packed:=by
  intro p q h
  apply payload_injective
  funext j
  rw [payload_row,payload_row,← p.scatter_packed,← q.scatter_packed,h]
theorem compact_injective:Function.Injective compact:=by
  intro p q h
  apply packed_injective
  simpa only [expand_compact] using congrArg expand h
theorem narrow_scalar (p:Wire):p.compact 46=short p.narrow:=by
  have h:=scatter_digits p.compact 32 0
  rw [expand_compact,scatter_packed] at h
  change low (Subfield32.point p.narrow.val)=p.compact 46 at h
  rw [← h]
  apply Subtype.ext
  have h0:=(ProjectedPack.narrow _).mpr (point_H p.narrow)
  have hl:=join_split (Subfield32.point p.narrow.val)
  rw [h0,join,Subfield.coe_zero,mul_zero,add_zero] at hl
  exact hl
theorem wide_scalars (p:Wire) (j:Fin 23) (t:Fin 2) :
    p.compact ⟨2*j.val+t.val,by omega⟩=digit (p.wide j) t:=by
  let s:Fin 64:=⟨if j.val < 13 then j.val else j.val + 9,by split <;> omega⟩
  have hs:sublane s t=some ⟨2*j.val+t.val,by omega⟩:=by
    simp only [s,sublane]
    split_ifs <;> first | rfl | omega
  have hw:p.row s=p.wide j:=by
    simp only [s,row]
    split_ifs <;> first | rfl | omega
  have h:=scatter_digits p.compact s t
  rw [expand_compact,scatter_packed,hs,hw] at h
  exact h.symm
def ofCompact (a:Compact):Wire where
  wide j:=join (a ⟨2*j.val,by omega⟩) (a ⟨2*j.val+1,by omega⟩)
  narrow:=short.symm (a 46)
@[simp] theorem of_compact (p:Wire):ofCompact p.compact=p:=by
  have he (j:Fin 23) :
      join (p.compact ⟨2*j.val,by omega⟩) (p.compact ⟨2*j.val+1,by omega⟩)=p.wide j:=by
    rw [show p.compact ⟨2*j.val,by omega⟩=low (p.wide j) from p.wide_scalars j 0,
      show p.compact ⟨2*j.val+1,by omega⟩=high (p.wide j) from p.wide_scalars j 1,
      join_split]
  simp only [ofCompact,he,narrow_scalar,Equiv.symm_apply_apply]
@[simp] theorem compact_of (a:Compact):(ofCompact a).compact=a:=by
  funext i
  by_cases hi:i.val=46
  · have he:i=46:=Fin.ext hi
    rw [he,narrow_scalar]
    exact short.apply_symm_apply _
  let j:Fin 23:=⟨i.val/2,by omega⟩
  let t:Fin 2:=⟨i.val%2,by omega⟩
  have he:(⟨2*j.val+t.val,by omega⟩:Fin 47)=i:=Fin.ext (by dsimp [j,t]; omega)
  rw [← he,wide_scalars]
  have h01:t=0∨t=1:=by omega
  rcases h01 with ht | ht <;> simp [digit,ofCompact,ht]
def equiv:Wire ≃ Compact:=⟨compact,ofCompact,of_compact,compact_of⟩
end Wire
abbrev WireWord:=Fin (2^22)→Option Wire
def partialWord (Y:WireWord):Partial:=fun j => (Y j).map Wire.packed
theorem partial_admissible (Y:WireWord) :
    ∀ j v,partialWord Y j=some v→admissible v:=by
  intro j v h
  obtain ⟨p,_,rfl⟩:=Option.map_eq_some_iff.mp h
  exact p.valid
def candidates (R:Outer) (Y:WireWord):Finset Message :=
  letI:Fintype Message:=Fintype.ofFinite _
  univ.filter fun x => 211977≤(ProjectedCode.support (encode R) x (partialWord Y)).card
theorem has_support {R:Outer} {Y:WireWord} :
    ∀ x∈candidates R Y,211977≤(ProjectedCode.support (encode R) x (partialWord Y)).card :=
  by
    intro x hx
    simp only [candidates,mem_filter,mem_univ,true_and] at hx
    exact hx
theorem list_size {R:Outer} (hr:Valid R) (Y:WireWord) :
    (candidates R Y).card≤940:=outer_bound hr _ has_support
theorem wire_recovery {R:Outer} (hr:Valid R) {Y:WireWord} {x:Message}
    (hx:x∈candidates R Y) :
    from47 (to47 x)=x ∧ ∀ r,(Wire.ofCompact (to47 x r)).row=fun s => restore x s r:=by
  have hsup:=has_support (R:=R) (Y:=Y) x hx
  have he:=(recover hr (partial_admissible Y) (x:=x) hsup).1
  refine ⟨he,?_⟩
  intro r
  rw [← Wire.scatter_packed,← Wire.expand_compact,Wire.compact_of]
  change scatter (fun i => from47 (to47 x) i r)=_
  rw [he]
  rfl
theorem marked_positions (R:Outer) (Y:WireWord) (a:Fin 65536→Compact) :
    ProjectedCode.support (encode R) (from47 a) (partialWord Y) =
      univ.filter fun j => some (enc47 R a j)=(Y j).map Wire.compact:=by
  ext j
  simp only [ProjectedCode.support,mem_filter,mem_univ,true_and,encode47,partialWord]
  cases Y j with
  | none => simp
  | some p =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun h => (compress_expand _).symm.trans (congrArg compress h),
      fun h => (congrArg expand h).trans p.expand_compact⟩
open KBB
theorem wire_transfer {R:Outer} (hr:Valid R) (Y:WireWord) :
    let S:=candidates R Y
    (collide S).card≤Nat.choose 940 2 * (22 * Fintype.card E2 ^ 21)^2 ∧
    ∀ u∉collide S,∀ y:E2 × E2,(pinned S u y).card≤1 ∧
    ∀ (Ti:Ty.TInst6) (p:Four.FrontOut) (c:StackClaim6),
      let o:Four.PhaseOutput:=(c,Four.afterFrob Ti p)
      let cs:=six u y o
      (S.biUnion (batchBad cs)).card≤940*5 ∧
      ∀ z∉S.biUnion (batchBad cs),∀ t:E2,
        let b:=ProgB.claimOfBH o.1 (probe u.1 y.1 :: probe u.2 y.2 :: o.2) z
        let w:=weights b
        (S.biUnion (bad w b.2 t)).card≤940 ∧
        ∀ η∉S.biUnion (bad w b.2 t),∀ x∈S,
          claim x (mixed w η)=target b.2 t η →
          from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
          x∈pinned S u y∧Four.phaseHolds o (stack (restore x)):=by
  have hp:=pin_transfer hr (partial_admissible Y) (candidates R Y) has_support
  exact ⟨hp.1,fun u hu y =>
    ⟨(hp.2 u hu y).1,fun Ti p c => (hp.2 u hu y).2 (c,Four.afterFrob Ti p) rfl⟩⟩
end
end Lvm6.ProjectedPack
