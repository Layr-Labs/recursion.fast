import LvmWhirWeights
import LvmVEqCodec
import LvmXLayout
import RecursionFast.Library.Oracle
import PackedBundle0102
import LvmE2QFieldCorrect
import Lvm6LeafBlock
import PackedBundle0149
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def NV.val (π : ByteArray) : NV → Val
  | .rd o w => .e (eOfBytes (((bl π).drop o).take w))
  | .draw a => .c (chalOf a)
  | .cap ht w => .cap ht w
  | .rows i ps wd oc lb os => .rows i ps (os.map fun o => padRowOf kOfBytes wd oc (((bl π).drop o).take lb))
section Sim
variable (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) (π : ByteArray)
end Sim
end Lvm6.V
end
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def replay : VerifierProgram Bool → List Val → Bool
  | .ret b, [] => b
  | .read k, .e x :: tr => replay (k x) tr
  | .sample k, .c c :: tr => replay (k c) tr
  | .commit ht w k, .cap ht' w' :: tr => (ht == ht' && w == w') && replay k tr
  | .query i ps k, .rows i' ps' r :: tr => (i == i' && ps == ps') && replay (k r) tr
  | _, _ => false
@[simp] theorem replay_fail (tr : List Val) : replay .fail tr = false := by cases tr <;> rfl
section RSim
variable (S : Scheme) (Lg : Log) (p0 : VerifierProgram Bool)
variable (L : List Lev)
end RSim
section Congr
variable {S T : Scheme} (hrw : S.rw = T.rw) (hE : S.decE = T.decE) (hc : S.chal = T.chal)
  (hcap : S.capOf = T.capOf) (hocc : S.occ = T.occ) (hK : S.decK = T.decK)
include hrw hE hc hcap hocc hK
end Congr
def schemeP (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6V sh vk (fun x acc => replay (prog x) acc.reverse) with P := prog }
def scheme6VM (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) : Scheme :=
  { scheme6V sh vk dec with ok := fun c x => hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩ }
def schemePM (m : List UInt8) (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse) with P := prog }
end Lvm6.V
end
section
section ScopeLvm6VFast
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def replayP {α : Type} : VerifierProgram α → List Val → Option (α × List Val)
  | .ret a, tr => some (a, tr)
  | .read k, .e x :: tr => replayP (k x) tr
  | .sample k, .c c :: tr => replayP (k c) tr
  | .commit ht w k, .cap ht' w' :: tr => if ht = ht' ∧ w = w' then replayP k tr else none
  | .query i ps k, .rows i' ps' r :: tr => if i = i' ∧ ps = ps' then replayP (k r) tr else none
  | _, _ => none
theorem replay_eq (p : VerifierProgram Bool) : ∀ tr, replay p tr = match replayP p tr with
    | some (b, []) => b
    | _ => false := by
  induction p with
  | ret b => intro tr; cases tr <;> rfl
  | fail => intro tr; cases tr <;> rfl
  | grind _ _ _ => intro tr; cases tr <;> rfl
  | read k ih =>
    intro tr
    rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v <;> first | rfl | exact ih _ _
  | sample k ih =>
    intro tr
    rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v <;> first | rfl | exact ih _ _
  | commit ht w k ih =>
    intro tr; rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v with
      | cap ht' w' =>
        simp only [replay, replayP]
        by_cases h : ht = ht' ∧ w = w'
        · obtain ⟨rfl, rfl⟩ := h; simp [ih]
        · rw [if_neg h]
          have : (ht == ht' && w == w') = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
          rw [this, Bool.false_and]
      | _ => rfl
  | query i ps k ih =>
    intro tr; rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v with
      | rows i' ps' r =>
        simp only [replay, replayP]
        by_cases h : i = i' ∧ ps = ps'
        · obtain ⟨rfl, rfl⟩ := h; simp [ih]
        · rw [if_neg h]
          have : (i == i' && ps == ps') = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
          rw [this, Bool.false_and]
      | _ => rfl
theorem replayP_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) :
    ∀ tr, replayP (p.bind f) tr = (replayP p tr).bind fun r => replayP (f r.1) r.2 := by
  induction p with
  | ret a => intro tr; rfl
  | fail => intro tr; cases tr <;> rfl
  | grind _ _ _ => intro tr; cases tr <;> rfl
  | read k ih =>
    intro tr
    rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v <;> first | rfl | exact ih _ _
  | sample k ih =>
    intro tr
    rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v <;> first | rfl | exact ih _ _
  | commit ht w k ih =>
    intro tr; rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v with
      | cap ht' w' =>
        simp only [VerifierProgram.bind, replayP]
        split
        · exact ih _
        · rfl
      | _ => rfl
  | query i ps k ih =>
    intro tr; rcases tr with _ | ⟨v, tr⟩
    · rfl
    · cases v with
      | rows i' ps' r =>
        simp only [VerifierProgram.bind, replayP]
        split
        · exact ih _ _
        · rfl
      | _ => rfl
def Twin {α β : Type} (R : ByteArray → β → α → Prop) (p : VerifierProgram α)
    (fp : ByteArray → List NV → Option (β × List NV)) : Prop :=
  ∀ π tr, Option.Rel (fun (b : β × List NV) (a : α × List Val) => R π b.1 a.1 ∧ a.2 = b.2.map (NV.val π))
    (fp π tr) (replayP p (tr.map (NV.val π)))
theorem twin_ret {α β : Type} (R : ByteArray → β → α → Prop) {a : α} {b : ByteArray → β} (h : ∀ π, R π (b π) a) :
    Twin R (.ret a) (fun π tr => some (b π, tr)) := fun π _ => Option.Rel.some ⟨h π, rfl⟩
theorem twin_bind {α β α' β' : Type} {R : ByteArray → β → α → Prop} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : ByteArray → List NV → Option (β × List NV)} {f : α → VerifierProgram α'}
    {fg : β → ByteArray → List NV → Option (β' × List NV)} (hp : Twin R p fp)
    (hf : ∀ π b a, R π b a → ∀ tr, Option.Rel (fun (b : β' × List NV) (a : α' × List Val) =>
      R' π b.1 a.1 ∧ a.2 = b.2.map (NV.val π)) (fg b π tr) (replayP (f a) (tr.map (NV.val π)))) :
    Twin R' (p.bind f) (fun π tr => (fp π tr).bind fun r => fg r.1 π r.2) := by
  intro π tr
  dsimp only
  rw [replayP_bind]
  have h := hp π tr
  rcases hf1 : fp π tr with _ | b <;> rcases hr1 : replayP p (tr.map (NV.val π)) with _ | a <;>
    rw [hf1, hr1] at h
  · exact Option.Rel.none
  · cases h
  · cases h
  · cases h with
    | some h =>
      obtain ⟨hR, hrest⟩ := h
      simp only [Option.bind_some]
      rw [hrest]
      exact hf π b.1 a.1 hR b.2
def fRead : ByteArray → List NV → Option ((Nat × Nat) × List NV)
  | _, .rd o w :: tr => some ((o, w), tr)
  | _, _ => none
def readR (π : ByteArray) (ow : Nat × Nat) (x : E) : Prop := eOfBytes (((bl π).drop ow.1).take ow.2) = x
theorem twin_read : Twin readR VerifierProgram.readScalar fRead := by
  intro π tr
  rcases tr with _ | ⟨v, tr⟩
  · exact Option.Rel.none
  · cases v with
    | rd o w => exact Option.Rel.some ⟨rfl, rfl⟩
    | _ => exact Option.Rel.none
def fSample : ByteArray → List NV → Option (Digest × List NV)
  | _, .draw a :: tr => some (a, tr)
  | _, _ => none
def chalR (_ : ByteArray) (a : Digest) (c : E) : Prop := chalOf a = c
theorem twin_sample : Twin chalR VerifierProgram.sampleChallenge fSample := by
  intro π tr
  rcases tr with _ | ⟨v, tr⟩
  · exact Option.Rel.none
  · cases v with
    | draw a => exact Option.Rel.some ⟨rfl, rfl⟩
    | _ => exact Option.Rel.none
theorem limb_eOfBytes (l : List UInt8) (j : Fin 3) : (eOfBytes l).limb j = kOfBytes (l.drop (8 * j.val)) :=
  congrFun (Equiv.apply_symm_apply (CompPoly.Extension.Ext.equivFn BF64.ext3Params)
    (fun j : Fin BF64.ext3Params.d => kOfBytes (l.drop (8 * j.val)))) j
@[inline] def fe2At (π : ByteArray) (o : Nat) : FE2 := ⟨Lvm.kAt π o, Lvm.kAt π (o + 8)⟩
@[inline] def fe2OfAns (a : Digest) : FE2 := fe2At (Lvm.digestBytes a) 0
theorem e2OfE_read16 (π : ByteArray) (o : Nat) :
    e2OfE (eOfBytes (((bl π).drop o).take 16)) = FE2.toE2 (fe2At π o) := by
  simp only [e2OfE, limb_eOfBytes, FE2.toE2, fe2At]
  congr 1
  · refine (Lvm.VEq.toBF64_kAt_of π o _ fun i hi => ?_).symm
    rw [show 8 * (0 : Fin 3).val = 0 from rfl, List.drop_zero, get!_bl, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  · refine (Lvm.VEq.toBF64_kAt_of π (o + 8) _ fun i hi => ?_).symm
    rw [show 8 * (1 : Fin 3).val = 8 from rfl, get!_bl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop, Nat.add_assoc]
theorem e2OfE_chal (a : Digest) : e2OfE (chalOf a) = FE2.toE2 (fe2OfAns a) := by
  simp only [e2OfE, chalOf, limb_eOfBytes, FE2.toE2, fe2OfAns, fe2At]
  congr 1
  · refine (Lvm.VEq.toBF64_kAt_of _ 0 _ fun i hi => ?_).symm
    rw [Lvm.VEq.get!_digestBytes, Nat.zero_add]; rfl
  · refine (Lvm.VEq.toBF64_kAt_of _ 8 _ fun i hi => ?_).symm
    rw [Lvm.VEq.get!_digestBytes, show 8 * (1 : Fin 3).val = 8 from rfl, Lvm.VEq.getD_drop_bytes]
end Lvm6.V
end ScopeLvm6VFast
section ScopeLvm6VFastW
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm
open LeanVM.Protocol.Compile hiding Proof Bytes Word
@[inline] def decRd (π : ByteArray) (o w : Nat) : FE2 :=
  if w = 16 then fe2At π o else FE2.ofE2 (e2OfE (eOfBytes (((bl π).drop o).take w)))
theorem toE2_decRd (π : ByteArray) (o w : Nat) :
    FE2.toE2 (decRd π o w) = e2OfE (eOfBytes (((bl π).drop o).take w)) := by
  unfold decRd
  split
  · subst_vars; exact (e2OfE_read16 π o).symm
  · rfl
theorem twin_map {α β α' β' : Type} {R : ByteArray → β → α → Prop} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : ByteArray → List NV → Option (β × List NV)} (f : α → α') (g : ByteArray → β → β')
    (hp : Twin R p fp) (hg : ∀ π b a, R π b a → R' π (g π b) (f a)) :
    Twin R' (p.bind fun a => .ret (f a)) (fun π tr => (fp π tr).map fun r => (g π r.1, r.2)) := by
  have := twin_bind (R' := R') (f := fun a => VerifierProgram.ret (f a)) (fg := fun b π tr => some (g π b, tr)) hp
    (fun π b a hR tr => Option.Rel.some ⟨hg π b a hR, rfl⟩)
  intro π tr
  have h := this π tr
  dsimp only at h ⊢
  rcases hf : fp π tr with _ | r
  · rw [hf] at h; simpa using h
  · rw [hf] at h; simpa using h
theorem twin_bind' {α β α' β' : Type} {R : ByteArray → β → α → Prop} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : ByteArray → List NV → Option (β × List NV)} {f : α → VerifierProgram α'}
    {fg : β → ByteArray → List NV → Option (β' × List NV)} (hp : Twin R p fp)
    (hf : ∀ π b a, R π b a → ∀ tr, Option.Rel (fun (b : β' × List NV) (a : α' × List Val) =>
      R' π b.1 a.1 ∧ a.2 = b.2.map (NV.val π)) (fg b π tr) (replayP (f a) (tr.map (NV.val π)))) :
    Twin R' (p >>= f) (fun π tr => (fp π tr).bind fun r => fg r.1 π r.2) := twin_bind hp hf
theorem twin_map' {α β α' β' : Type} {R : ByteArray → β → α → Prop} {R' : ByteArray → β' → α' → Prop}
    {p : VerifierProgram α} {fp : ByteArray → List NV → Option (β × List NV)} (f : α → α') (g : ByteArray → β → β')
    (hp : Twin R p fp) (hg : ∀ π b a, R π b a → R' π (g π b) (f a)) :
    Twin R' (p >>= fun a => pure (f a)) (fun π tr => (fp π tr).map fun r => (g π r.1, r.2)) := twin_map f g hp hg
def fReadF (π : ByteArray) (tr : List NV) : Option (FE2 × List NV) :=
  (fRead π tr).map fun r => (decRd π r.1.1 r.1.2, r.2)
def fSamples : Nat → ByteArray → List NV → Option (List Digest × List NV)
  | 0, _, tr => some ([], tr)
  | k + 1, π, tr => (fSample π tr).bind fun r => (fSamples k π r.2).map fun s => (r.1 :: s.1, s.2)
theorem twin_samples : ∀ k, Twin (fun _ (as : List Digest) cs => as.map chalOf = cs)
    (VerifierProgram.sampleChallenges k) (fSamples k)
  | 0 => twin_ret _ (b := fun _ => []) fun _ => rfl
  | k + 1 => by
    have h := twin_bind' (R' := fun _ (as : List Digest) cs => as.map chalOf = cs)
      (f := fun x => VerifierProgram.sampleChallenges k >>= fun xs => pure (x :: xs))
      (fg := fun a π tr => (fSamples k π tr).map fun s => (a :: s.1, s.2)) twin_sample
      (fun π a c hc tr => by
        simp only [chalR] at hc
        have h2 := twin_map' (R' := fun _ (as : List Digest) cs => as.map chalOf = cs) (fun xs => c :: xs)
          (fun _ s => a :: s) (twin_samples k) (fun π s cs hs => by simp [hs, hc]) π tr
        exact h2)
    intro π tr
    exact h π tr
end Lvm6.V
end ScopeLvm6VFastW
end
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
abbrev VF (β : Type) : Type := ByteArray → List NV → Option (β × List NV)
@[inline] def VF.bind {β γ : Type} (fp : VF β) (fg : β → VF γ) : VF γ :=
  fun π tr => (fp π tr).bind fun r => fg r.1 π r.2
@[inline] def VF.pure {β : Type} (b : β) : VF β := fun _ tr => some (b, tr)
@[inline] def VF.guard {β : Type} (c : Bool) (fk : VF β) : VF β := fun π tr => if c then fk π tr else none
abbrev TwinF {α β : Type} (d : β → α) (p : VerifierProgram α) (fp : VF β) : Prop :=
  Twin (fun _ b a => d b = a) p fp
theorem tw_bind {α β α' β' : Type} {d : β → α} {d' : β' → α'} {p : VerifierProgram α} {fp : VF β}
    {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : TwinF d p fp)
    (hf : ∀ b, TwinF d' (f (d b)) (fg b)) : TwinF d' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp fun π b a h tr => by subst h; exact hf b π tr
theorem tw_bindR {α β α' β' : Type} {R : ByteArray → β → α → Prop} {d' : β' → α'} {p : VerifierProgram α}
    {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'} (hp : Twin R p fp)
    (hf : ∀ π b a, R π b a → ∀ tr, Option.Rel (fun (b : β' × List NV) (a : α' × List Val) =>
      d' b.1 = a.1 ∧ a.2 = b.2.map (NV.val π)) (fg b π tr) (replayP (f a) (tr.map (NV.val π)))) :
    TwinF d' (p >>= f) (VF.bind fp fg) :=
  twin_bind hp hf
theorem tw_pure {α β : Type} {d : β → α} {a : α} {b : β} (h : d b = a) :
    TwinF d (pure a) (VF.pure b) :=
  twin_ret _ (b := fun _ => b) fun _ => h
theorem replayP_fail {α : Type} (tr : List Val) : replayP (VerifierProgram.fail : VerifierProgram α) tr = none := by
  cases tr <;> rfl
theorem tw_guard {α β : Type} {d : β → α} (c : Prop) [Decidable c] (fc : Bool) (hc : c ↔ fc = true)
    {k : VerifierProgram α} {fk : VF β} (hk : TwinF d k fk) :
    TwinF d (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none
theorem tw_sample {α' β' : Type} {d' : β' → α'} {f : E → VerifierProgram α'} {fg : Digest → VF β'}
    (hf : ∀ a, TwinF d' (f (chalOf a)) (fg a)) :
    TwinF d' (VerifierProgram.sampleChallenge >>= f) (VF.bind fSample fg) :=
  tw_bindR twin_sample fun π a c h tr => by
    simp only [chalR] at h
    subst h
    exact hf a π tr
theorem tw_skipRead {α' β' : Type} {d' : β' → α'} {k : VerifierProgram α'} {fk : VF β'} (hk : TwinF d' k fk) :
    TwinF d' (VerifierProgram.readScalar >>= fun _ => k) (VF.bind fRead fun _ => fk) :=
  tw_bindR twin_read fun π _ _ _ tr => hk π tr
def tE : FE2 →+* E2 := FE2.ringEquivE2.toRingHom
theorem coe_tE : (⇑tE : FE2 → E2) = FE2.toE2 := rfl
section MapLemmas
variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')
theorem map_foldl_add (l : List F) (acc : F) :
    φ (l.foldl (· + ·) acc) = (l.map φ).foldl (· + ·) (φ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, map_add]
theorem map_sumF (l : List F) : φ (sumF l) = sumF (l.map φ) := by
  unfold sumF; rw [map_foldl_add, map_zero]
theorem map_polyEvalF (l : List F) (x : F) : φ (polyEvalF l x) = polyEvalF (l.map φ) (φ x) := by
  unfold polyEvalF
  induction l with
  | nil => simp
  | cons c l ih => simp only [List.foldr_cons, List.map_cons, map_add, map_mul, ih]
theorem map_foldPairsF (r : F) : ∀ l : List F, (foldPairsF r l).map φ = foldPairsF (φ r) (l.map φ)
  | a :: b :: rest => by
    simp only [foldPairsF, List.map_cons, map_add, map_mul, map_one, map_foldPairsF r rest]
  | [_] => rfl
  | [] => rfl
theorem map_foldl_foldPairs (pt : List F) : ∀ mle : List F,
    (pt.foldl (fun cur r => foldPairsF r cur) mle).map φ =
      (pt.map φ).foldl (fun cur r => foldPairsF r cur) (mle.map φ) := by
  induction pt with
  | nil => intro mle; rfl
  | cons r pt ih => intro mle; simp only [List.foldl_cons, List.map_cons]; rw [ih, map_foldPairsF]
theorem map_headD (l : List F) : φ (l.headD 0) = (l.map φ).headD 0 := by
  cases l <;> simp
theorem map_multilinearEvalF (mle pt : List F) :
    φ (multilinearEvalF mle pt) = multilinearEvalF (mle.map φ) (pt.map φ) := by
  unfold multilinearEvalF; rw [map_headD, map_foldl_foldPairs]
theorem map_eqAtF : ∀ (pt : List F) (w : ℕ), φ (eqAtF pt w) = eqAtF (pt.map φ) w
  | [], _ => map_one φ
  | r :: rs, w => by
    simp only [eqAtF, List.map_cons, map_mul, apply_ite (⇑φ), map_add, map_one, map_eqAtF rs]
theorem map_getD (l : List F) (i : ℕ) : φ (l.getD i 0) = (l.map φ).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp
end MapLemmas
theorem toE2_sumF (l : List FE2) : FE2.toE2 (sumF l) = sumF (l.map FE2.toE2) := map_sumF tE l
theorem toE2_polyEvalF (l : List FE2) (x : FE2) :
    FE2.toE2 (polyEvalF l x) = polyEvalF (l.map FE2.toE2) (FE2.toE2 x) := map_polyEvalF tE l x
theorem toE2_multilinearEvalF (mle pt : List FE2) :
    FE2.toE2 (multilinearEvalF mle pt) = multilinearEvalF (mle.map FE2.toE2) (pt.map FE2.toE2) :=
  map_multilinearEvalF tE mle pt
theorem toE2_eqAtF (pt : List FE2) (w : ℕ) : FE2.toE2 (eqAtF pt w) = eqAtF (pt.map FE2.toE2) w :=
  map_eqAtF tE pt w
theorem toE2_getD (l : List FE2) (i : ℕ) : FE2.toE2 (l.getD i 0) = (l.map FE2.toE2).getD i 0 :=
  map_getD tE l i
theorem toE2_add' (a b : FE2) : FE2.toE2 (a + b) = FE2.toE2 a + FE2.toE2 b := map_add tE a b
theorem toE2_mul' (a b : FE2) : FE2.toE2 (a * b) = FE2.toE2 a * FE2.toE2 b := map_mul tE a b
theorem toE2_one' : FE2.toE2 1 = 1 := map_one tE
theorem toE2_zero' : FE2.toE2 0 = 0 := map_zero tE
theorem toE2_eq_iff (a b : FE2) : FE2.toE2 a = FE2.toE2 b ↔ decide (a = b) = true := by
  rw [decide_eq_true_iff]
  exact ⟨fun h => FE2.toE2_injective h, fun h => h ▸ rfl⟩
theorem tw_e2Read : TwinF FE2.toE2 e2Read fReadF :=
  twin_map' (R := readR) (fun x => e2OfE x) (fun π ow => decRd π ow.1 ow.2) twin_read fun π ow x hR => by
    simp only [readR] at hR
    rw [toE2_decRd, hR]
def fE2Reads : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind fReadF fun x => VF.bind (fE2Reads n) fun xs => VF.pure (x :: xs)
theorem tw_e2Reads : ∀ n, TwinF (List.map FE2.toE2) (e2Reads n) (fE2Reads n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => e2Reads n >>= fun xs => pure (x :: xs)) tw_e2Read fun x =>
      tw_bind (tw_e2Reads n) fun xs => tw_pure rfl
theorem powOK_iff (g : ℕ) (a : Digest) :
    LeanVM.Protocol.Verifier.powOK g (chalOf a) ↔ pw g (answerBits a) = true := by
  rw [LeanVM.Protocol.Verifier.powOK, pw, decide_eq_true_iff, Lvm.VEq.answerBits_eq]
def fE2Sample (g : ℕ) : VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (pw g (answerBits a)) (VF.pure (fe2OfAns a))
theorem tw_e2Sample (g : ℕ) : TwinF FE2.toE2 (e2Sample g) (fE2Sample g) :=
  tw_skipRead (tw_sample fun a =>
    tw_guard _ _ (powOK_iff g a) (tw_pure (e2OfE_chal a).symm))
def fRoundPoly (count : ℕ) (claim : FE2) : Option FE2 → VF (List FE2)
  | none => VF.bind fReadF fun c0 => VF.bind (fE2Reads (count - 2)) fun tail =>
      VF.pure (c0 :: (claim + sumF tail) :: tail)
  | some r => VF.bind (fE2Reads (count - 1)) fun tail => VF.pure ((claim + r * sumF tail) :: tail)
theorem tw_roundPoly (count : ℕ) (claim : FE2) : ∀ mode : Option FE2,
    TwinF (List.map FE2.toE2) (roundPolyE2 count (FE2.toE2 claim) (mode.map FE2.toE2))
      (fRoundPoly count claim mode)
  | none => by
    show TwinF (List.map FE2.toE2) (e2Read >>= fun c0 => e2Reads (count - 2) >>= fun tail =>
      pure (c0 :: (FE2.toE2 claim + sumF tail) :: tail)) (VF.bind fReadF fun c0 =>
        VF.bind (fE2Reads (count - 2)) fun tail => VF.pure (c0 :: (claim + sumF tail) :: tail))
    refine tw_bind tw_e2Read fun c0 => tw_bind (tw_e2Reads _) fun tail => tw_pure ?_
    simp only [List.map_cons, toE2_add', toE2_sumF]
  | some r => by
    show TwinF (List.map FE2.toE2) (e2Reads (count - 1) >>= fun tail =>
      pure ((FE2.toE2 claim + FE2.toE2 r * sumF tail) :: tail))
        (VF.bind (fE2Reads (count - 1)) fun tail => VF.pure ((claim + r * sumF tail) :: tail))
    refine tw_bind (tw_e2Reads _) fun tail => tw_pure ?_
    simp only [List.map_cons, toE2_add', toE2_mul', toE2_sumF]
def fSumcheck (g : ℕ) (claim : FE2) (count : ℕ) : List (Option FE2) → VF (List FE2 × FE2)
  | [] => VF.pure ([], claim)
  | mode :: modes => VF.bind (fRoundPoly count claim mode) fun msg => VF.bind (fE2Sample g) fun c =>
      VF.bind (fSumcheck g (polyEvalF msg c) count modes) fun res => VF.pure (c :: res.1, res.2)
def scD (r : List FE2 × FE2) : List E2 × E2 := (r.1.map FE2.toE2, FE2.toE2 r.2)
theorem tw_sumcheck (g count : ℕ) : ∀ (modes : List (Option FE2)) (claim : FE2),
    TwinF scD (sumcheckE2 g (FE2.toE2 claim) count (modes.map (Option.map FE2.toE2)))
      (fSumcheck g claim count modes)
  | [], _ => tw_pure rfl
  | mode :: modes, claim =>
    tw_bind (f := fun msg => e2Sample g >>= fun c => sumcheckE2 g (polyEvalF msg c) count
        (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1, res.2))
      (tw_roundPoly count claim mode) fun msg =>
      tw_bind (f := fun c => sumcheckE2 g (polyEvalF (msg.map FE2.toE2) c) count
          (modes.map (Option.map FE2.toE2)) >>= fun res => pure (c :: res.1, res.2))
        (tw_e2Sample g) fun c => by
        try dsimp only
        rw [← toE2_polyEvalF]
        exact tw_bind (tw_sumcheck g count modes _) fun res => tw_pure rfl
theorem tw_sumcheckPlain (g count n : ℕ) (claim : FE2) :
    TwinF scD (sumcheckE2 g (FE2.toE2 claim) count (List.replicate n none))
      (fSumcheck g claim count (List.replicate n none)) := by
  have h := tw_sumcheck g count (List.replicate n none) claim
  rwa [List.map_replicate] at h
end Lvm6.V
end
