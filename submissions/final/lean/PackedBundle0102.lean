import LvmWhirWeights
import LvmFrontMech
import LvmKeccakRmfeLit
section ScopeLvmWireKernel
set_option autoImplicit false
namespace Lvm.WK
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
def nextS (y0 s tb : Bool) : Bool := if tb then y0 && s else y0 || s
theorem le_iff_nextS (y0 s : Bool) (y t : ℕ) :
    2 * y + y0.toNat + s.toNat ≤ t ↔ y + (nextS y0 s (t % 2 == 1)).toNat ≤ t / 2 := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> cases y0 <;> cases s <;>
    simp [nextS, h] <;> (clear * - y t h; omega)
end Lvm.WK
end ScopeLvmWireKernel
section ScopeLvmWhirProb
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
section
variable {α β : Type}
theorem retExp_shift (g : α → List Ev → ENNReal) :
    ∀ (r : VerifierProgram α) (h₀ l m : List Ev), retExp g h₀ (l ++ m) r = retExp g (h₀ ++ l) m r
  | .ret a, h₀, l, m => by simp [retExp]
  | .fail, h₀, l, m => by simp [retExp]
  | .read k, h₀, l, m => by simp [retExp]
  | .grind b k, h₀, l, m => by simp [retExp]
  | .commit ht w k, h₀, l, m => by simp [retExp]
  | .sample k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_shift g (k c) h₀ l _
  | .query i ps k, h₀, l, m => by
    simp only [retExp, List.append_assoc]
    split <;> rename_i h
    · exact retExp_shift g _ h₀ l _
    · rfl
theorem retExp_bind (g : β → List Ev → ENNReal) (f : α → VerifierProgram β) :
    ∀ (q : VerifierProgram α) (h₀ l : List Ev),
      retExp g h₀ l (q.bind f) = retExp (fun a h ↦ retExp g h [] (f a)) h₀ l q
  | .ret a, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    rw [← retExp_shift, List.append_nil]
  | .fail, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .read k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .grind b k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .commit ht w k, h₀, l => by simp [VerifierProgram.bind, retExp]
  | .sample k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ retExp_bind g f (k c) h₀ _
  | .query i ps k, h₀, l => by
    simp only [VerifierProgram.bind, retExp]
    split
    · exact retExp_bind g f _ h₀ _
    · rfl
theorem commits_append_sample (h : List Ev) (c : E) : commits (h ++ [Ev.sample c]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]
theorem commits_append_query (h : List Ev) (rows : List (List K)) :
    commits (h ++ [Ev.query rows]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]
theorem retExp_queryP (g : List (List K) → List Ev → ENNReal) (h₀ l : List Ev) (i : ℕ)
    (ps : List ℕ) :
    retExp g h₀ l (queryOpenings i ps) = match answer (h₀ ++ l) i ps with
      | some rows => g rows (h₀ ++ l ++ [Ev.query rows])
      | none => 0 := by
  simp only [queryOpenings, retExp]
  split <;> rename_i h <;> simp [h, List.append_assoc]
theorem retExp_sampleE (g : E → List Ev → ENNReal) (h₀ l : List Ev) :
    retExp g h₀ l sampleChallenge =
      (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, g c (h₀ ++ l ++ [Ev.sample c]) := by
  simp [sampleChallenge, retExp, List.append_assoc]
theorem retExp_sampleN (G : List E → ENNReal) :
    ∀ (n : ℕ) (h₀ l : List Ev), retExp (fun v _ ↦ G v) h₀ l (sampleChallenges n) =
      (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (List.ofFn f)
  | 0, h₀, l => by
    simp only [sampleChallenges, retExp, pow_zero, one_mul]
    rw [Fintype.sum_unique]
    simp
  | n + 1, h₀, l => by
    rw [sampleChallenges, show (do let x ← sampleChallenge; let xs ← sampleChallenges n; return x :: xs : VerifierProgram (List E)) =
      sampleChallenge.bind fun x ↦ (sampleChallenges n).bind fun xs ↦ ret (x :: xs) from rfl, retExp_bind,
      retExp_sampleE]
    have hin : ∀ c h, retExp (fun v _ ↦ G v) h [] ((sampleChallenges n).bind fun xs ↦ ret (c :: xs)) =
        (Fintype.card E : ENNReal)⁻¹ ^ n * ∑ f : Fin n → E, G (c :: List.ofFn f) := by
      intro c h
      rw [retExp_bind]
      have : (fun a (h' : List Ev) ↦ retExp (fun v _ ↦ G v) h' [] (ret (c :: a))) =
          fun a _ ↦ G (c :: a) := by
        funext a h'; simp [retExp]
      rw [this]
      exact retExp_sampleN (fun v ↦ G (c :: v)) n h []
    simp only [hin]
    rw [pow_succ, ← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card E : ENNReal)⁻¹ ^ n)]
    congr 1
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ E).sum_comp]
    exact Fintype.sum_congr _ _ fun cf ↦ by simp [Fin.consEquiv, List.ofFn_succ]
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirProb
section ScopeLvmFrontCommitDoom
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
section
def firstWord (h : List Ev) : Option Word := (commits h).head?.map (·.2.2)
variable {εmax T : ENNReal}
end
end LeanVM.Protocol.EndToEnd.Front
end ScopeLvmFrontCommitDoom
section ScopeLvm6VS1Drv
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast
def hdrOkWithM (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat)
    (vk c : Digest) (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == m.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)
theorem get7_extract (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size) :
    (π.extract 0 n).get! 7 = π.data.getD 7 0 := by
  have h7 : 7 < π.data.size := by rw [ByteArray.size] at hs; omega
  have e : (π.extract 0 n).get! 7 = (π.extract 0 n).data[7]! := rfl
  rw [e, ByteArray.data_extract]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h7]
  rfl
theorem hdrOkWithM_ver (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : Nat) (vk c : Digest) (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size)
    (hv : π.data.getD 7 0 ≠ m.getD 7 0) :
    hdrOkWithM m leafS nodeS nStar vk c (π.extract 0 n) = false := by
  have h : ((List.range 8).all fun i => (π.extract 0 n).get! i == m.getD i 0) = false := by
    rw [List.all_eq_false]
    exact ⟨7, by simp, by rw [get7_extract π n hn hs]; simpa using hv⟩
  simp only [hdrOkWithM, h, Bool.false_and]
end Lvm6.V
end ScopeLvm6VS1Drv
section ScopeLvm6WhirGround
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
open scoped ENNReal
section
variable {α β : Type}
inductive NoMv : VerifierProgram α → Prop where
  | ret (a : α) : NoMv (VerifierProgram.ret a)
  | fail : NoMv VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMv (k c)) → NoMv (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMv (k rows)) → NoMv (VerifierProgram.query i ps k)
theorem NoMv.after {p q : VerifierProgram α} (hp : NoMv p) :
    ∀ {l : List Ev}, p.after l = some q → NoMv q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
    | query hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
theorem NoMv.not_isMove {q : VerifierProgram α} (hq : NoMv q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]
theorem NoMv.noMove {p : VerifierProgram α} (hp : NoMv p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove
theorem noMv_queryP (i : ℕ) (ps : List ℕ) : NoMv (queryOpenings i ps) :=
  NoMv.query fun rows ↦ NoMv.ret rows
theorem commits_append_read (h : List Ev) (x : E) : commits (h ++ [Ev.read x]) = commits h := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [commits, ih]
end
structure PwIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  dec : E → F
  pw : ℕ → E → Prop
  pwDec : ∀ g c, Decidable (pw g c)
  m : ℕ
  card_E : Fintype.card E = m * Fintype.card F
  fiber : ∀ y : F, (univ.filter fun c : E ↦ dec c = y).card = m
  gmax : ℕ
  card_pw : ∀ g ≤ gmax, ∀ P : Finset F,
    (@Finset.card E (@Finset.filter E (fun c ↦ pw g c ∧ dec c ∈ P)
      (fun c ↦ @instDecidableAnd _ _ (pwDec g c) inferInstance) univ) : ℝ≥0∞) ≤
      (2 : ℝ≥0∞)⁻¹ ^ g * (m * P.card)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (P : PwIface F)
instance PwIface.decPw (g : ℕ) : DecidablePred (P.pw g) := P.pwDec g
theorem card_pw_tuple {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
      ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card := by
  classical
  let s : (Fin (k + 1) → F) → Fin (k + 1) → Finset E := fun u i ↦
    if i = 0 then univ.filter fun c ↦ P.pw g c ∧ P.dec c ∈ ({u 0} : Finset F)
    else univ.filter fun c ↦ P.dec c = u i
  have hsub : (univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S) ⊆
      S.biUnion fun u ↦ Fintype.piFinset (s u) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_biUnion]
    refine ⟨_, hf.2.2, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp [s, hf.2.1]
    · simp [s, hi]
  have hcard : ∀ u, ((Fintype.piFinset (s u)).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by
    intro u
    rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_succ]
    have h0 : ((s u 0).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * (P.m * 1) := by
      have := P.card_pw g hg {u 0}
      simpa [s] using this
    have hs : ∀ i : Fin k, ((s u i.succ).card : ℝ≥0∞) = P.m := by
      intro i
      simp only [s, Fin.succ_ne_zero, ↓reduceIte]
      exact_mod_cast P.fiber (u i.succ)
    simp only [hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] at h0 ⊢
    calc ((s u 0).card : ℝ≥0∞) * (P.m : ℝ≥0∞) ^ k ≤ (2 : ℝ≥0∞)⁻¹ ^ g * P.m * (P.m : ℝ≥0∞) ^ k := by
          gcongr
      _ = (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := by ring
  calc ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card : ℝ≥0∞)
      ≤ ((S.biUnion fun u ↦ Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ u ∈ S, ((Fintype.piFinset (s u)).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, (2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) := Finset.sum_le_sum fun u _ ↦ hcard u
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
open Classical in
theorem pwCount_le {g : ℕ} (hg : g ≤ P.gmax) (k : ℕ) (S : Finset (Fin (k + 1) → F)) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) *
        ((univ.filter fun f : Fin (k + 1) → E ↦ P.pw g (f 0) ∧ (fun i ↦ P.dec (f i)) ∈ S).card :
          ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
  have hF : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hm : (P.m : ℝ≥0∞) ≠ 0 := by
    intro h
    have := P.card_E
    have hE : 0 < Fintype.card E := Fintype.card_pos
    rw [Nat.cast_eq_zero.mp h, zero_mul] at this
    omega
  calc _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ (k + 1) * ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) *
          S.card) := by
        gcongr; exact card_pw_tuple P hg k S
    _ = (2 : ℝ≥0∞)⁻¹ ^ g * S.card / (Fintype.card F : ℝ≥0∞) ^ (k + 1) := by
        rw [P.card_E, Nat.cast_mul, ENNReal.mul_inv (Or.inl hm) (Or.inr hF), mul_pow,
          div_eq_mul_inv, ENNReal.inv_pow]
        have hmk : ((P.m : ℝ≥0∞)⁻¹) ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1) = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel hm (by simp), one_pow]
        calc (P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1) *
              ((2 : ℝ≥0∞)⁻¹ ^ g * (P.m : ℝ≥0∞) ^ (k + 1) * S.card)
            = ((P.m : ℝ≥0∞)⁻¹ ^ (k + 1) * (P.m : ℝ≥0∞) ^ (k + 1)) *
                ((2 : ℝ≥0∞)⁻¹ ^ g * S.card * (Fintype.card F : ℝ≥0∞)⁻¹ ^ (k + 1)) := by ring
          _ = _ := by rw [hmk, one_mul]
open Classical in
noncomputable def grpE (F : Type) [Fintype F] (g k : ℕ) (P : (Fin (k + 1) → F) → Prop) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ g * ((univ.filter P).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ (k + 1)
def gv {F : Type} [Zero F] {k : ℕ} (v : List F) : Fin k → F := fun i ↦ v.getD i 0
structure ChalIface (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  rd : E → F
  grp : ℕ → ℕ → VerifierProgram (List F)
  sep : VerifierProgram Unit
  gmax : ℕ
  grpSpec : ∀ (g k : ℕ), g ≤ gmax → ∀ (Inv : List (ℕ × ℕ × Word) → Prop)
    (Good : (Fin (k + 1) → F) → List (ℕ × ℕ × Word) → Prop) (e : ℝ≥0∞), e < 1 →
    (∀ cs, Inv cs → grpE F g k (fun u ↦ ¬ Good u cs) ≤ e) →
    Spec (grp g k) (fun h ↦ Inv (commits h)) (fun v h ↦ Good (gv v) (commits h)) e 0 0
  sepSpec : ∀ (Inv : List (ℕ × ℕ × Word) → Prop) (εmax T : ℝ≥0∞),
    Spec sep (fun h ↦ Inv (commits h)) (fun _ h ↦ Inv (commits h)) εmax T T
end Lvm6.Whir
end ScopeLvm6WhirGround
