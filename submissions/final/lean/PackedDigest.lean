import PackedBundle0320
import PackedBundle0316
namespace Lvm6.Balanced.LatePoint
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.V Lvm6.X LeanVM.Parameters Polynomial Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section


open Adaptive.DensePruning
abbrev Coordinate := Fin (2^64)
def lanes (a : Digest) (i : Fin 4) : Coordinate := ((packBytes a.toList).getD i 0).toFin

theorem lanes_injective : Function.Injective lanes := by
  intro a b eq
  apply packBytes_digest_inj
  have ha : (packBytes a.toList).length = 4 := by simp [packBytes_length]
  have hb : (packBytes b.toList).length = 4 := by simp [packBytes_length]
  refine List.ext_getElem (ha.trans hb.symm) ?_
  intro i hi hj
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
  exact BitVec.toFin_inj.mp (congrFun eq ⟨i,by omega⟩)
abbrev Hidden (l : Fin 3) (log : Log) :=
  {i : Fin (domainSize l) // DomainLog.lookup log l.val (i.val/4) = none}
/-- Missing digest queries at a level, indexed by the group encoded in
the last eight bytes of the request. -/
abbrev HiddenGroup (l : Fin 3) (log : Log) :=
  {g : Fin (domainSize l / 4) // DomainLog.lookup log l.val g.val = none}

theorem domain_groups (l : Fin 3) : 4 * (domainSize l / 4) = domainSize l := by
  fin_cases l <;> decide

def hiddenKey {l : Fin 3} {log : Log} (g : HiddenGroup l log) : ByteArray :=
  DomainLog.request l.val g.val.val

theorem hiddenKey_missing {l : Fin 3} {log : Log} (g : HiddenGroup l log) :
    hiddenKey g ∉ log.map Prod.fst := by
  intro h
  obtain ⟨e,he,hq⟩ := List.mem_map.mp h
  exact List.find?_eq_none.mp g.property e he (decide_eq_true hq)

theorem hiddenKey_injective {l : Fin 3} {log : Log} :
    Function.Injective (hiddenKey (l := l) (log := log)) := by
  intro g h e
  have eq := congrArg (fun q : ByteArray => (packBytes q.data.toList).getD 1 0) e
  unfold hiddenKey at eq
  rw [(DomainLog.request_words _ _).2,(DomainLog.request_words _ _).2] at eq
  have bound : domainSize l / 4 ≤ 2^64 := by fin_cases l <;> decide
  have he := congrArg BitVec.toNat eq
  rw [toNat_toWord (lt_of_lt_of_le g.val.isLt bound),
    toNat_toWord (lt_of_lt_of_le h.val.isLt bound)] at he
  exact Subtype.ext (Fin.ext he)

def hiddenSplit (l : Fin 3) (log : Log) :
    Hidden l log ≃ HiddenGroup l log × Fin 4 where
  toFun i := (⟨⟨i.val.val/4,by have := domain_groups l; omega⟩,i.property⟩,
    ⟨i.val.val%4,by omega⟩)
  invFun x := ⟨⟨4*x.1.val.val+x.2.val,by have := domain_groups l; omega⟩,by
    dsimp only
    rw [show (4*x.1.val.val+x.2.val)/4 = x.1.val.val by omega]
    exact x.1.property⟩
  left_inv i := by apply Subtype.ext; apply Fin.ext; dsimp only; omega
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext; apply Fin.ext; dsimp only; omega
    · apply Fin.ext; dsimp only; omega

theorem hidden_card (l : Fin 3) (log : Log) :
    Fintype.card (Hidden l log) = Fintype.card (HiddenGroup l log) * 4 := by
  rw [Fintype.card_congr (hiddenSplit l log),Fintype.card_prod,Fintype.card_fin]

private theorem lane_card : Fintype.card Digest = Fintype.card (Fin 4 → Coordinate) := by
  calc
    _ = 2^256 := fintype_card_digest
    _ = (2^64)^4 := by rw [← pow_mul]
    _ = Fintype.card Coordinate ^ Fintype.card (Fin 4) :=
      congrArg₂ (fun x y : Nat => x^y) (Fintype.card_fin (2^64)).symm (Fintype.card_fin 4).symm
    _ = _ := Fintype.card_fun.symm

def digestLanes : Digest ≃ (Fin 4 → Coordinate) :=
  Equiv.ofBijective lanes ((Fintype.bijective_iff_injective_and_card lanes).mpr
    ⟨lanes_injective,lane_card⟩)

/-- The actual little-endian decoder, applied to all missing digests,
is a bijection onto the assignments counted in hidden_count. -/
def digestCompletion (l : Fin 3) (log : Log) :
    (HiddenGroup l log → Digest) ≃ (Hidden l log → Coordinate) :=
  ((Equiv.refl (HiddenGroup l log)).arrowCongr digestLanes).trans
    ((Equiv.curry _ _ _).symm.trans ((hiddenSplit l log).symm.arrowCongr (Equiv.refl _)))

theorem digestCompletion_apply {l : Fin 3} {log : Log}
    (a : HiddenGroup l log → Digest) (i : Hidden l log) :
    (digestCompletion l log a i).val =
      Wire.le (Wire.bytes (a (hiddenSplit l log i).1)) (8*(i.val.val%4)) 8 :=
  DomainLog.answer_word _ _ (by omega)

theorem digestCompletion_count (l : Fin 3) (log : Log) (S : Finset (Hidden l log → Coordinate)) :
    (univ.filter fun a => digestCompletion l log a ∈ S).card = S.card := by
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr ((digestCompletion l log).subtypeEquiv
    (q := fun x => x ∈ S) (fun _ => Iff.rfl))).trans (Fintype.card_coe S)

def positions (l : Fin 3) : Hidden l [] ≃ Position l where
  toFun i := i.val
  invFun i := ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def iid (l : Fin 3) : (HiddenGroup l [] → Digest) ≃ (Position l → Word) :=
  (digestCompletion l []).trans ((positions l).arrowCongr wordEquiv.symm)

theorem iid_apply (l : Fin 3) (a : HiddenGroup l [] → Digest) (i : Position l) :
    (iid l a i).toNat =
    Packed674.Layer.little ⟨(a (hiddenSplit l [] ((positions l).symm i)).1).toArray⟩
      (8*(i.val%4)) 8 := by
  rw [Packed674.Layer.little_eq _ _ (by omega)]
  exact digestCompletion_apply a ((positions l).symm i)

local instance : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm

theorem marked_digest (l : Fin 3) :
    (univ.filter (fun a => MarkedFamily (iid l a))).card * 2^256 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  let e := Equiv.subtypeEquiv (iid l)
    (p := fun a => MarkedFamily (iid l a)) (q := fun w => MarkedFamily w) (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l)]
  simpa only [Fintype.card_subtype] using marked64 l

theorem repeated_digest (l : Fin 3) :
    (univ.filter (fun a => Repeats 16 (iid l a))).card * 2^288 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  have hw : Fintype.card Word = 2^64 :=
    (Fintype.card_congr wordEquiv).trans (Fintype.card_fin _)
  have h := repeat_16 (domainSize l) (by fin_cases l <;> decide) Word hw
  let e := Equiv.subtypeEquiv (iid l)
    (p := fun a => Repeats 16 (iid l a)) (q := fun w => Repeats 16 w) (fun _ => Iff.rfl)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l),
    Fintype.card_fun]
  change _ ≤ Fintype.card Word ^ Fintype.card (Fin (domainSize l))
  rw [Fintype.card_fin]
  exact h

private theorem add_bad {m r t n : Nat} (a : m * 2^256 ≤ n) (b : r * 2^288 ≤ n)
    (h : t ≤ m+r) : t * 2^255 ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  rw [Nat.mul_assoc, show (2:Nat)^255 * 2 = 2^256 by decide, Nat.mul_two]
  exact (Nat.mul_le_mul_right _ h).trans (by
    rw [Nat.add_mul]
    exact Nat.add_le_add a ((Nat.mul_le_mul_left r (by decide : (2:Nat)^256 ≤ 2^288)).trans b))

theorem bad_domain (l : Fin 3) :
    (univ.filter (fun a => MarkedFamily (iid l a) ∨ Repeats 16 (iid l a))).card * 2^255 ≤
      Fintype.card (HiddenGroup l [] → Digest) := by
  rw [Finset.filter_or]
  have h := Finset.card_union_le
    (univ.filter (fun a => MarkedFamily (iid l a)))
    (univ.filter (fun a => Repeats 16 (iid l a)))
  have a := marked_digest l
  have b := repeated_digest l
  exact add_bad a b h

theorem separate_keys {l k : Fin 3} {L : Log} (g : HiddenGroup l L) (h : HiddenGroup k L)
    (eq : hiddenKey g = hiddenKey h) : l = k := by
  have e := congrArg (fun q : ByteArray => (packBytes q.data.toList).getD 0 0) eq
  unfold hiddenKey at e
  rw [(DomainLog.request_words _ _).1,(DomainLog.request_words _ _).1] at e
  fin_cases l <;> fin_cases k <;> first | rfl | exact absurd e (by decide)

end
end Lvm6.Balanced.LatePoint
