import TruncatedMerkleCollision

/- The address includes commitment, height and offset. For a fixed address and
   decoder, a single root demands at most one label, even if descent stops early.
   Proofs here concern abstract decoded paths and tables, not a particular parser. -/
namespace Addressed180
open Multiproof.TruncatedMerkle RecursionFast
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 900000
abbrev Label := (Fin 22 → Fin 256) × Fin 16
abbrev Tail := (Fin 9 → Fin 256) × Fin 16
def front (d : Digest) : Label :=
    (fun j => digestEquiv d ⟨j.val, by omega⟩,
     ⟨(digestEquiv d 22).val % 16, Nat.mod_lt _ (by decide)⟩)
def rear (d : Digest) : Tail :=
    (fun j => digestEquiv d ⟨23+j.val, by omega⟩,
     ⟨(digestEquiv d 22).val / 16, by omega⟩)

theorem inject (a b : Digest) (x : front a = front b) (y : rear a = rear b) :
    a = b := by
  apply digestEquiv.injective
  funext i
  by_cases h : i.val < 22
  · exact congrFun (congrArg Prod.fst x) ⟨i.val,h⟩
  by_cases he : i.val = 22
  · have hi : i = 22 := Fin.ext he
    rw [hi]
    have h₁ : (digestEquiv a 22).val % 16 = (digestEquiv b 22).val % 16 :=
      congrArg (fun z : Label => z.2.val) x
    have h₂ : (digestEquiv a 22).val / 16 = (digestEquiv b 22).val / 16 :=
      congrArg (fun z : Tail => z.2.val) y
    apply Fin.ext
    omega
  · have e := congrFun (congrArg Prod.fst y) ⟨i.val - 23, by omega⟩
    have h23 : 23 ≤ i.val := by omega
    simpa only [rear, Nat.add_sub_of_le h23] using e

attribute [local irreducible] Finset.univ
theorem fiber (x : Label) :
    (satisfying fun a : Digest => front a = x).card ≤ 2 ^ 76 := by
  apply (card_fiber_le front rear x inject).trans
  simp [Tail]

theorem hitCount (targets : Finset Label) :
    (satisfying fun a : Digest => front a ∈ targets).card ≤ targets.card * 2^76 :=
  card_filter_mem_le front targets _ fiber

-- The three most significant bytes of LE64(d[16..24]) must be below 2 as a whole.
def window (d : Digest) : Fin 3 → Fin 256 :=
  fun j => digestEquiv d ⟨21 + j.val, by omega⟩
def other (d : Digest) : Fin 29 → Fin 256 :=
  fun j => digestEquiv d ⟨if j.val < 21 then j.val else j.val+3, by split <;> omega⟩
def allowed (a : Fin 2) : Fin 3 → Fin 256 :=
  fun j => if j.val = 0 then ⟨a.val,by omega⟩ else 0

theorem gateCount :
    (satisfying fun a : Digest => window a ∈ Finset.univ.image allowed).card ≤ 2^233 := by
  have h : ∀ x, (satisfying fun a : Digest => window a = x).card ≤ 2 ^ 232 := by
    intro x
    refine (card_fiber_le window other x ?_).trans (by simp)
    intro a b ha hb
    apply digestEquiv.injective
    funext i
    by_cases l : i.val < 21
    · simpa only [other, ite_eq_left l] using congrFun hb ⟨i.val,by omega⟩
    by_cases r : i.val < 24
    · have e := congrFun ha ⟨i.val - 21, by omega⟩
      simp only [window, Nat.add_sub_of_le (show 21 ≤ i.val by omega)] at e
      exact e
    · have e := congrFun hb ⟨i.val - 3, by omega⟩
      simp only [other, ite_eq_right (show ¬i.val - 3 < 21 by omega), Nat.sub_add_cancel
          (show 3 ≤ i.val by omega)] at e
      exact e
  refine (card_filter_mem_le window _ _ h).trans ((Nat.mul_le_mul_right _ Finset.card_image_le).trans ?_)
  simp

section Tables
variable {K V : Type} [DecidableEq K]
abbrev Table (K V : Type) := K → Option V
def put (d : Table K V) (k : K) (v : V) : Table K V := Function.update d k (some v)

-- Newest event is the head. An additional preimage forks the choices.
def choices : List (K × V) → List (Table K V)
  | [] => [fun _ => none]
  | (k,v)::L =>
    let n := (choices L).map (fun d => put d k v)
    if k ∈ L.map Prod.fst then choices L ++ n else n

def splits : List (K × V) → ℕ
  | [] => 0
  | (k,_)::L => splits L + (if k ∈ L.map Prod.fst then 1 else 0)

theorem branchCount (L : List (K × V)) : (choices L).length = 2 ^ splits L := by
  induction L with
  | nil => simp [choices,splits]
  | cons e L ih =>
    obtain ⟨k,v⟩ := e
    by_cases h : k ∈ L.map Prod.fst <;> simp [choices,splits,h,ih,pow_succ, Nat.mul_two]

-- Coherence of the opened multiproof is expressed by a single partial map, not
-- one choice per occurrence. Its domain can be any adversarial subset.
theorem cover (L : List (K × V)) (asked : Table K V)
    (ok : ∀ k v, asked k = some v → (k,v) ∈ L) :
    ∃ d ∈ choices L, ∀ k v, asked k = some v → d k = some v := by
  classical
  induction L generalizing asked with
  | nil =>
    exact ⟨fun _ => none,by simp [choices],fun k v h => (List.not_mem_nil (ok k v h)).elim⟩
  | cons e L ih =>
    obtain ⟨k,v⟩ := e
    by_cases old : ∀ x y, asked x = some y → (x,y) ∈ L
    · obtain ⟨d,hd,he⟩ := ih asked old
      by_cases h : k ∈ L.map Prod.fst
      · exact ⟨d,by simp [choices,h,hd],he⟩
      · refine ⟨put d k v,by simp [choices,h]; exact ⟨d,hd,rfl⟩,?_⟩
        intro x y a
        have ne : x ≠ k := by
          rintro rfl
          exact h (List.mem_map.mpr ⟨(x,y),old x y a,rfl⟩)
        simpa [put,ne] using he x y a
    · push Not at old
      obtain ⟨x,y,hx,hn⟩ := old
      have hp := (List.mem_cons.mp (ok x y hx)).resolve_right hn
      cases hp
      let rest := Function.update asked k none
      have valid : ∀ i w, rest i = some w → (i,w) ∈ L := by
        intro i w hw
        by_cases eq : i = k
        · simp [rest,eq] at hw
        · have h : asked i = some w := by simpa [rest,eq] using hw
          exact (List.mem_cons.mp (ok i w h)).resolve_left (by simp [eq])
      obtain ⟨d,hd,he⟩ := ih rest valid
      refine ⟨put d k v,?_,?_⟩
      · have hm : put d k v ∈ (choices L).map (fun d => put d k v) :=
          List.mem_map.mpr ⟨d,hd,rfl⟩
        unfold choices
        split
        · exact List.mem_append_right _ hm
        · exact hm
      · intro i w hw
        by_cases eq : i = k
        · subst i
          simpa [put] using hx.symm.trans hw
        · simpa [put,eq] using he i w (by simpa [rest,eq] using hw)

-- Compute the label demanded at the end of a fixed address, from just the
-- pre-challenge table. A missing parent stops descent without inventing labels.
def demand (child : V → Bool → K) (d : Table K V) (root : K) : List Bool → Option K
  | [] => some root
  | b :: bs => (d root).bind fun w => demand child d (child w b) bs

-- If a post-challenge table differs only at keys outside the frozen demands,
-- every path, including those reaching missing nodes, is unchanged.
omit [DecidableEq K] in
theorem stable (child : V → Bool → K) (pre post : Table K V) (root : K)
    (noLate : ∀ path k, demand child pre root path = some k → pre k = post k) (path : List Bool) :
    demand child pre root path = demand child post root path := by
  induction path generalizing root with
  | nil => rfl
  | cons bit path ih =>
    have same := noLate [] root rfl
    simp only [demand,← same]
    cases h : pre root with
    | none => rfl
    | some w =>
      apply ih
      intro p k hp
      exact noLate (bit::p) k (by simp [demand,h,hp])

-- A list of activated caps with their branch decoders requests at most one
-- target apiece, even when several caps share the same label.
theorem targetCount (child : V → Bool → K) (roots : List (K × Table K V)) (p : List Bool) :
    ((roots.filterMap fun r => demand child r.2 r.1 p).toFinset).card ≤ roots.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

-- Extend a history by a single new query. Every child decoder agrees with
-- some old decoder everywhere except possibly at that exact addressed key.
theorem parent (L : List (K × V)) (k : K) (v : V) (d : Table K V)
    (hd : d ∈ choices ((k,v)::L)) :
    ∃ p ∈ choices L, d = p ∨ d = put p k v := by
  have hh : d ∈ choices L ∨ d ∈ (choices L).map (fun p => put p k v) := by
    unfold choices at hd
    split at hd
    · exact List.mem_append.mp hd
    · exact Or.inr hd
  rcases hh with h | h
  · exact ⟨d,h,Or.inl rfl⟩
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    exact ⟨p,hp,Or.inr eq.symm⟩

def value (child : V → Bool → K) (d : Table K V) (r : K) (p : List Bool) : Option V :=
  (demand child d r p).bind d

theorem freshAway (child : V → Bool → K) (d : Table K V) (r k : K) (v : V)
    (away : ∀ a, demand child d r a ≠ some k) (p : List Bool) :
    value child d r p = value child (put d k v) r p := by
  have noLate : ∀ a i, demand child d r a = some i → d i = put d k v i := by
    intro a i h
    have ne : i ≠ k := by rintro rfl; exact away a h
    simp [put,ne]
  unfold value
  rw [← stable child d (put d k v) r noLate p]
  cases he : demand child d r p with
  | none => rfl
  | some i => exact noLate p i he

-- No later extension of a frozen history can change even one leaf of the
-- chosen word unless a later answer hits a demanded key of some live branch.
theorem freeze (child : V → Bool → K) (root : K) (L : List (K × V))
    (future : List (K × V))
    (safe : ∀ e ∈ future, ∀ d ∈ choices L, ∀ a, demand child d root a ≠ some e.1)
    (post : Table K V) (hp : post ∈ choices (future ++ L)) :
    ∃ pre ∈ choices L, (∀ a, demand child pre root a = demand child post root a) ∧
      ∀ p, value child pre root p = value child post root p := by
  induction future generalizing post with
  | nil => exact ⟨post,hp,fun _ => rfl,fun _ => rfl⟩
  | cons e rest ih =>
    obtain ⟨k,v⟩ := e
    obtain ⟨d,hd,h⟩ := parent (rest ++ L) k v post hp
    obtain ⟨pre,hpre,haddr,hval⟩ := ih (fun e he => safe e (List.mem_cons_of_mem _ he)) d hd
    refine ⟨pre,hpre,?_⟩
    rcases h with h | h <;> subst post
    · exact ⟨haddr,hval⟩
    · have away : ∀ a, demand child d root a ≠ some k := by
        intro a
        rw [← haddr a]
        exact safe (k,v) (by simp) pre hpre a
      refine ⟨fun a => (haddr a).trans (stable child d _ root ?_ a),
        fun p => (hval p).trans (freshAway child d root k v away p)⟩
      intro a i ha
      have ne : i ≠ k := by rintro rfl; exact away a ha
      simp [put,ne]

end Tables
#print axioms Addressed180.freeze
#print axioms Addressed180.gateCount
#print axioms Addressed180.hitCount
#print axioms Addressed180.cover
#print axioms Addressed180.stable
end Addressed180
