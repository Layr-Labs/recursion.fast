import ProjectedPackWire
import ProjectedStage
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset ProjectedCode ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
section Extension
variable {n k:ℕ}
def linear (r:ProjectedCode.Rows H n k):(Fin k→E2) →ₗ[E2] (Fin n→E2) :=
  LinearMap.pi (matrixRow r)
theorem linear_eq (r:ProjectedCode.Rows H n k) :
    (linear r:(Fin k→E2)→Fin n→E2)=extendOne r coord:=by
  funext x j
  exact (extended r x j).symm
theorem linear_certificate {r:ProjectedCode.Rows H n k} {A L z:ℕ}
    (hr:Scalar r A L z) (hL:(L+1)*(L+1) < 2^32) :
    Whole (linear r) A L z:=by
  rw [linear_eq]
  exact single hr (by rw [card_H];exact hL) coord
private theorem scalar_at {B:Type} {Ω:Finset (Fin n)} {y c:Fin n→B} {j:Fin n}
    (h:j∈scalarAgree Ω y c):c j=y j:=(mem_filter.mp h).2
theorem range_list {r:ProjectedCode.Rows H n k} {A L z:ℕ}
    (hr:Whole (linear r) A L z) :
    listBound (LinearMap.range (linear r)) A L:=by
  intro y
  let C:=LinearMap.range (linear r)
  have h : ∀ c∈(C:Set (Fin n→E2)),∃ x,∀ j,linear r x ((Equiv.refl _) j)=c j:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,fun _ => rfl⟩
  refine (card_le_card ?_).trans (wordList (Equiv.refl _) _ hr (C:Set _) h y)
  intro c hc
  obtain ⟨h₁,h₂⟩:=(mem_filter.mp hc).2
  refine mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans (card_le_card ?_)⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,scalar_at hj⟩
theorem range_identified {r:ProjectedCode.Rows H n k} {A L z t:ℕ}
    (hr:Whole (linear r) A L z) (ht:z < t) :
    determines (LinearMap.range (linear r)) t:=by
  rintro S hs _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  exact congrArg _ (hr.unique x y S (lt_of_lt_of_le ht hs) he)
theorem range_inverse {r:ProjectedCode.Rows H n k} {A L z:ℕ}
    (hr:Whole (linear r) A L z) (hz:z < n) :
    ∃ D:(Fin n→E2) →ₗ[E2] (Fin k→E2),Function.LeftInverse D (linear r):=by
  have hi:Function.Injective (linear r):=by
    intro x y he
    exact hr.unique x y univ (by simpa using hz) (fun j _ => congrFun he j)
  obtain ⟨D,hD⟩:=LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨D,fun x => DFunLike.congr_fun hD x⟩
end Extension
abbrev decoder:=(Fin (2^22)→E2) →ₗ[E2] (Fin 65536→E2)
def code (R:Outer):=LinearMap.range (linear R)
theorem stage_certificate {R:Outer} (hr:Valid R) :
    listBound (code R) 211977 940∧determines (code R) 211977 ∧
    ∃ D:decoder,Function.LeftInverse D (linear R):=by
  have h:=linear_certificate hr (by decide)
  exact ⟨range_list h,range_identified h (by decide),range_inverse h (by decide)⟩
def sites (Y:WireWord):=univ.filter fun j => (Y j).isSome
def received (Y:WireWord):Group E2 16 (2^22) :=
  fun i j => (partialWord Y j).getD 0 i
def encoded (R:Outer) (x:Message):Group E2 16 (2^22) :=
  fun i => linear R (x i)
theorem encoded_eq (R:Outer) (x:Message) (j:Fin (2^22)) (i:Fin 16) :
    encoded R x i j=encode R x j i:=by
  rw [encoded,linear_eq]
  rfl
theorem positions (R:Outer) (Y:WireWord) (x:Message) :
    agree (sites Y) (received Y) (encoded R x) =
      support (encode R) x (partialWord Y):=by
  ext j
  rw [ProjectedMatrix.Puncture.coord,sites,mem_filter,support,mem_filter]
  simp only [mem_univ,true_and,received,encoded_eq,partialWord]
  cases Y j with
  | none => simp
  | some p => simp [funext_iff]
theorem score_claim (x:Message) (a:Fin 65536→Packed) :
    score (fun i r => a r i) x=claim x a:=by
  simp only [score,ProjectedMatrix.rowSum,claim,inner,mul_comm]
theorem unpack_encoded {R:Outer} {D:decoder} (hd:Function.LeftInverse D (linear R))
    (x:Message):unpackRows D (encoded R x)=x:=by
  funext i
  exact hd (x i)
theorem encoded_unpack {R:Outer} {D:decoder} (hd:Function.LeftInverse D (linear R))
    {W:Group E2 16 (2^22)} (hw : ∀ i,W i∈code R) :
    encoded R (unpackRows D W)=W:=by
  funext i
  obtain ⟨x,hx⟩:=hw i
  change linear R (D (W i))=W i
  rw [← hx,hd x]
theorem mem_candidates {R:Outer} {Y:WireWord} {x:Message} :
    x∈candidates R Y↔211977≤(agree (sites Y) (received Y) (encoded R x)).card:=by
  rw [positions]
  simp only [candidates,mem_filter,mem_univ,true_and]
def initial (Y:WireWord) (w:WeightTable) (σ y η:E2):State E2 16 65536 (2^22) where
  Y:=received Y
  a:=fun i r => mixed w η r i
  σ:=target σ y η
theorem alternating (Y:WireWord) (w:WeightTable) (σ y η:E2) (R:Outer)
    (x:Message) :
    joint (sites Y) (halves (b:=8) (initial Y w σ y η).Y)
        (halves (encoded R x))=support (encode R) x (partialWord Y) ∧
    total (halves (b:=8) (initial Y w σ y η).a) (halves x)=claim x (mixed w η):=by
  rw [joint_halves,← score_halves]
  exact ⟨positions R Y x,score_claim x (mixed w η)⟩
variable {R:Outer} {Y:WireWord} {D:decoder} {w:WeightTable} {σ y η:E2}
theorem initial_encoded (hd:Function.LeftInverse D (linear R)) (x:Message) :
    valid (code R) (sites Y) 211977 D (initial Y w σ y η) (encoded R x) ↔
      x∈candidates R Y∧claim x (mixed w η)=target σ y η:=by
  have hc : ∀ i,encoded R x i∈code R:=fun i => ⟨x i,rfl⟩
  rw [valid,and_iff_right hc,unpack_encoded hd,mem_candidates]
  change _∧score (fun i r => mixed w η r i) x=_↔_
  rw [score_claim]
  rfl
theorem initial_valid (hd:Function.LeftInverse D (linear R)) (W:Group E2 16 (2^22)) :
    valid (code R) (sites Y) 211977 D (initial Y w σ y η) W ↔
      encoded R (unpackRows D W)=W∧unpackRows D W∈candidates R Y ∧
      claim (unpackRows D W) (mixed w η)=target σ y η:=by
  constructor
  · intro h
    have he:=encoded_unpack hd h.1
    refine ⟨he,(initial_encoded hd _).mp ?_⟩
    rwa [he]
  · rintro ⟨he,h⟩
    have hv:=(initial_encoded hd _).mpr h
    rwa [he] at hv
open KBB
theorem stage_transfer (hr:Valid R) (hd:Function.LeftInverse D (linear R))
    (Y:WireWord) :
    let S:=candidates R Y
    (collide S).card≤Nat.choose 940 2 * (22 * Fintype.card E2 ^ 21)^2 ∧
    ∀ u∉collide S,∀ v:E2 × E2,(pinned S u v).card≤1 ∧
    ∀ (Ti:Ty.TInst6) (p:Four.FrontOut) (c:StackClaim6),
      let o:Four.PhaseOutput:=(c,Four.afterFrob Ti p)
      let cs:=six u v o
      (S.biUnion (batchBad cs)).card≤940*5 ∧
      ∀ z∉S.biUnion (batchBad cs),∀ t:E2,
        let b:=ProgB.claimOfBH o.1 (probe u.1 v.1 :: probe u.2 v.2 :: o.2) z
        let w:=weights b
        (S.biUnion (bad w b.2 t)).card≤940 ∧
        ∀ η∉S.biUnion (bad w b.2 t),∀ W:Group E2 16 (2^22),
          valid (code R) (sites Y) 211977 D (initial Y w b.2 t η) W →
          let x:=unpackRows D W
          encoded R x=W∧from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
          x∈pinned S u v∧Four.phaseHolds o (stack (restore x)):=by
  have ht:=wire_transfer hr Y
  refine ⟨ht.1,?_⟩
  intro u hu v
  have hp:=ht.2 u hu v
  refine ⟨hp.1,?_⟩
  intro Ti p c
  have hb:=hp.2 Ti p c
  refine ⟨hb.1,?_⟩
  intro z hz t
  have he:=hb.2 z hz t
  refine ⟨he.1,?_⟩
  intro η hη W hv
  obtain ⟨hw,hx,hq⟩:=(initial_valid hd W).mp hv
  exact ⟨hw,he.2 η hη _ hx hq⟩
end
end Lvm6.ProjectedPack
