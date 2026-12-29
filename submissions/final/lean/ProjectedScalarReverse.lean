import LvmNovelBasis
import ProjectedScalarPair
namespace ProjectedMatrix.Puncture.Descent
open Finset ProjectedScalar ProjectedScalar.Gain ProjectedScalar.Probe
open ProjectedScalar.SoundFold ProjectedScalar.Fold ProjectedScalar.Claim
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {F:Type} [Field F] [DecidableEq F] {b k n m d ℓ A L:ℕ}
/-- A message has one column for each table position and one row for each live lane. -/
abbrev Grid (k b d:ℕ):=Fin k × Fin b ≃ (Fin d→Bool)
def grid (e:Grid k b d) : Table F d →ₗ[F] Group F b k where
  toFun v i j:=v (e (j,i))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def flatten (e:Grid k b d) (a:Group F b k):Table F d :=
  fun w => a (e.symm w).2 (e.symm w).1
omit [Field F] [DecidableEq F] in
theorem flat_at (e:Grid k b d) (a:Group F b k) (j:Fin k) (i:Fin b) :
    flatten e a (e (j,i))=a i j:=by simp only [flatten,Equiv.symm_apply_apply]
omit [DecidableEq F] in
theorem grid_flat (e:Grid k b d) (a:Group F b k) : grid e (flatten e a)=a:=
  funext fun i => funext fun j => flat_at e a j i
omit [DecidableEq F] in
theorem flat_grid (e:Grid k b d) (u:Table F d) : flatten e (grid e u)=u:=by
  funext w
  change u (e ((e.symm w).1,(e.symm w).2))=_
  rw [Prod.mk.eta,Equiv.apply_symm_apply]
omit [DecidableEq F] in
theorem score_grid (e:Grid k b d) (a:Group F b k) (u:Table F d) :
    score a (grid e u)=ProjectedScalar.dot (flatten e a) u:=by
  rw [ProjectedScalar.dot,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [flat_at]
  rfl
def encoded (E:Encoder F k n) (e:Grid k b d) (u:Table F d):Group F b n :=
  fun i => E (grid e u i)
omit [DecidableEq F] in
theorem decode {E:Encoder F k n} {D:Encoder F n k} (hd:Function.LeftInverse D E)
    (e:Grid k b d) (u:Table F d) : unpackRows D (encoded E e u)=grid e u:=
  funext fun _ => hd _
omit [DecidableEq F] in
theorem enc_dec {E:Encoder F k n} {D:Encoder F n k} (hd:Function.LeftInverse D E)
    (e:Grid k b d) (W:Group F b n) (hw:∀ i,W i∈LinearMap.range E) :
    encoded E e (flatten e (unpackRows D W))=W:=by
  funext i
  rw [encoded,grid_flat,unpackRows]
  obtain ⟨u,hu⟩:=hw i
  rw [← hu,hd u]
def received (E:Encoder F k n) (e:Grid k b d) (Ω:Finset (Fin n)) (Y:Group F (b*2) n):
    Word F (Table F d) (Fin b→F) (Fin n) where
  sites:=Ω
  enc j:={
    toFun u i:=encoded E e u i j
    map_add' u v:=by
      funext i
      simp only [encoded,map_add,Pi.add_apply]
    map_smul' z u:=by
      funext i
      simp only [encoded,map_smul,Pi.smul_apply,RingHom.id_apply] }
  left j i:=(halves Y).1 i j
  right j i:=(halves Y).2 i j
omit [DecidableEq F] in
theorem project (x:F) (W:Group F (b*2) n) :
    projectRows (diag b x) W=(halves W).1+x • (halves W).2:=by
  funext i j
  simp [projectRows,mix_at,act,diag,ite_mul]
theorem child_eq (E:Encoder F k n) (e:Grid k b d) (Ω:Finset (Fin n)) (Y:Group F (b*2) n)
    (x:F) (u:Table F d) :
    child (received E e Ω Y) x u=agree Ω (projectRows (diag b x) Y) (encoded E e u):=by
  ext j
  rw [project,child,mem_filter,coord]
  exact and_congr Iff.rfl funext_iff
theorem parent_eq (E:Encoder F k n) (e:Grid k b d) (Ω:Finset (Fin n)) (Y:Group F (b*2) n)
    (u v:Table F d) :
    parent (received E e Ω Y) u v=agree Ω Y (merge (encoded E e u,encoded E e v)):=by
  rw [← joint_halves,halves_merge]
  ext j
  rw [parent,mem_filter,joint,mem_inter,coord,coord]
  rw [funext_iff,funext_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
variable [Fintype F]
def candidates (E:Encoder F k n) (e:Grid k b d) (Ω:Finset (Fin n)) (Y:Group F (b*2) n)
    (A:ℕ) (x:F) :=
  univ.filter fun u => A≤(child (received E e Ω Y) x u).card
/-- Duplicating the encoded block embeds the candidate list into the existing
    two-block list bound. The decoder gives injectivity on tables. -/
theorem count {E:Encoder F k n} {D:Encoder F n k} (hd:Function.LeftInverse D E)
    (hl:listBound (LinearMap.range E) A L) (hq:(L+1)*(L+1)<Fintype.card F)
    (e:Grid k b d) (Ω:Finset (Fin n)) (Y:Group F (b*2) n) (x:F) :
    (candidates E e Ω Y A x).card≤L:=by
  let f:=fun u => (encoded E e u,encoded E e u)
  have hf:Function.Injective f:=by
    intro u v h
    have he:encoded E e u=encoded E e v:=congrArg Prod.fst h
    have h':=congrArg (fun z => flatten e (unpackRows D z)) he
    simp only [decode hd,flat_grid] at h'
    exact h'
  let Z:=projectRows (diag b x) Y
  rw [← card_image_of_injective _ hf]
  refine le_trans (card_le_card ?_) (parent_count hl hq Ω (Z,Z))
  intro w hw
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hw
  have hu':=(mem_filter.mp hu).2
  rw [child_eq] at hu'
  exact mem_filter.mpr ⟨mem_univ _,fun i => ⟨_,rfl⟩,fun i => ⟨_,rfl⟩,by
    simp only [joint,f,inter_self]; exact hu'⟩
end
end ProjectedMatrix.Puncture.Descent
namespace ProjectedMatrix.Puncture.Descent
open Finset ProjectedScalar ProjectedScalar.Gain ProjectedScalar.Probe
open ProjectedScalar.SoundFold ProjectedScalar.Fold ProjectedScalar.Claim
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
variable {F:Type} [Field F] [DecidableEq F] {b k n m d ℓ A L:ℕ}
/-- The row number occupies the low bits, so the two halves of a scalar
    fold are adjacent entries of the flattened table. -/
def indices (m b d:ℕ) (h:2^m*b=2^d):Grid (2^m) b d :=
  (finProdFinEquiv.trans (finCongr h)).trans (LeanVM.Protocol.Whir.bitsEquiv d).symm
theorem indices_apply (h:2^m*b=2^d) (j:Fin (2^m)) (i:Fin b) :
    indices m b d h (j,i)=probeBits (m:=m) i j:=by
  funext l
  rw [indices,Equiv.trans_apply,LeanVM.Protocol.Whir.bitsEquiv_symm_apply]
  rfl
omit [DecidableEq F] in
theorem next (h:2^m*b=2^d) (S:State F (b*2) (2^m) n)
    (t:Draws F d ℓ) (a:Fin ℓ→Fin 2→F) (g:Fin 2→F) (x β:F) :
    let e:=indices m b d h
    flatten e (scalarStep S t a g x β).a =
      stepWeight t (flatten e (halves S.a).1) (flatten e (halves S.a).2) x β:=by
  intro e
  funext w
  obtain ⟨⟨j,i⟩,rfl⟩:=e.surjective w
  rw [flat_at,stepWeight,flat_at,flat_at]
  rw [show e (j,i)=probeBits (m:=m) i j from indices_apply h j i]
  rfl
omit [DecidableEq F] in
theorem enc_fold (E:Encoder F k n) (e:Grid k b d) (u v:Table F d) (x:F) :
    projectRows (diag b x) (merge (encoded E e u,encoded E e v))=encoded E e (u+x • v):=by
  rw [project,halves_merge]
  funext i
  simp only [encoded,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
omit [DecidableEq F] in
theorem enc_merge {E:Encoder F k n} {D:Encoder F n k} (hd:Function.LeftInverse D E)
    (e:Grid k b d) (u v:Table F d) (S:State F (b*2) k n)
    {Ω:Finset (Fin n)} (ha:A≤(agree Ω S.Y (merge (encoded E e u,encoded E e v))).card)
    (hs:ProjectedScalar.dot (flatten e (halves S.a).1) u+
      ProjectedScalar.dot (flatten e (halves S.a).2) v=S.σ) :
    valid (LinearMap.range E) Ω A D S (merge (encoded E e u,encoded E e v)):=by
  refine ⟨?_,ha,?_⟩
  · intro i
    simp only [merge]
    split <;> exact ⟨_,rfl⟩
  · rw [score_halves,unmerge,total,unpackStack,decode hd,decode hd,score_grid,score_grid]
    exact hs
variable [CharP F 2]
/-- With no agreement loss, every valid child lifts to a parent with exactly
    the same set of agreeing positions. -/
theorem of_predecessors {E:Encoder F (2^m) n} {D:Encoder F n (2^m)}
    (hd:Function.LeftInverse D E) (Ω:Finset (Fin n)) (h:2^m*b=2^d)
    (S:State F (b*2) (2^m) n) (t:Draws F d ℓ) (a:Fin ℓ→Fin 2→F)
    (g:Fin 2→F) (x β:F)
    (hp:let e:=indices m b d h
        let w:=received E e Ω S.Y
        let p:=stepMessage t (flatten e (halves S.a).1) (flatten e (halves S.a).2) S.σ a g
        ∀ u,A+0≤(child w x u).card→ outgoing p x β u→predecessor w p A 0 x u) :
    pulls (LinearMap.range E) Ω A D S (scalarStep S t a g x β) (projectRows (diag b x)):=by
  intro W hw
  let e:=indices m b d h
  let u:=flatten e (unpackRows D W)
  have he:encoded E e u=W:=enc_dec hd e W hw.1
  have hA:A+0≤(child (received E e Ω S.Y) x u).card:=by
    rw [child_eq,he]
    exact hw.2.1
  have hout:=(stepWire t (flatten e (halves S.a).1) (flatten e (halves S.a).2) u S.σ a g x β).mp
  have hm:ProjectedScalar.dot (stepWeight t (flatten e (halves S.a).1)
      (flatten e (halves S.a).2) x β) u=stepTarget S.σ a g x β:=by
    rw [← next h S t a g x β,← score_grid,show grid e u=unpackRows D W from grid_flat e _]
    exact hw.2.2
  obtain ⟨v,w,hu,ha,_,⟨hσ,_⟩,hl⟩:=hp u hA (hout hm)
  have hs:=keep (received E e Ω S.Y) v w x
  rw [← hu] at hs
  rw [parent_eq] at ha
  rw [parent_eq,child_eq,he] at hs hl
  refine ⟨_,enc_merge hd e v w S ha hσ,?_,?_⟩
  · rw [enc_fold,← hu,he]
  · exact Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hl)))
theorem of_predecessors_loss {E:Encoder F (2^m) n} {D:Encoder F n (2^m)}
    (hd:Function.LeftInverse D E) (Ω:Finset (Fin n)) (h:2^m*b=2^d)
    (loss:ℕ) (S:State F (b*2) (2^m) n) (t:Draws F d ℓ) (a:Fin ℓ→Fin 2→F)
    (g:Fin 2→F) (x β:F)
    (hp:let e:=indices m b d h
        let w:=received E e Ω S.Y
        let p:=stepMessage t (flatten e (halves S.a).1) (flatten e (halves S.a).2) S.σ a g
        ∀ u,A+loss≤(child w x u).card→ outgoing p x β u→predecessor w p A loss x u) :
    pullsLoss (LinearMap.range E) Ω A loss D S (scalarStep S t a g x β) (projectRows (diag b x)):=by
  intro W hw
  let e:=indices m b d h
  let u:=flatten e (unpackRows D W)
  have he:encoded E e u=W:=enc_dec hd e W hw.1
  have hA:A+loss≤(child (received E e Ω S.Y) x u).card:=by
    rw [child_eq,he]
    exact hw.2.1
  have hout:=(stepWire t (flatten e (halves S.a).1) (flatten e (halves S.a).2) u S.σ a g x β).mp
  have hm:ProjectedScalar.dot (stepWeight t (flatten e (halves S.a).1)
      (flatten e (halves S.a).2) x β) u=stepTarget S.σ a g x β:=by
    rw [← next h S t a g x β,← score_grid,show grid e u=unpackRows D W from grid_flat e _]
    exact hw.2.2
  obtain ⟨v,w,hu,ha,_,⟨hσ,_⟩,hl⟩:=hp u hA (hout hm)
  have hs:=keep (received E e Ω S.Y) v w x
  rw [← hu] at hs
  rw [parent_eq] at ha
  rw [parent_eq,child_eq,he] at hs hl
  refine ⟨_,enc_merge hd e v w S ha hσ,?_,hs,hl⟩
  rw [enc_fold,← hu,he]
end
end ProjectedMatrix.Puncture.Descent
