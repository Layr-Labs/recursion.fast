import ColumnPlacement

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Each block leaves the low coordinates free and fixes a different
source prefix. The high-coordinate selector is disjoint from the free bits. -/
def term {F : Type} [Field F] (f : List F → F) (p : List F) (b : Block) :=
  f (p.take (10+b.bits) ++ bitsF b.src (11-b.bits)) *
    eqAtF (p.drop (10+b.bits)) b.dst

def eval {F : Type} [Field F] (f : List F → F) (p : List F) :=
  (blocks.map (term f p)).sum

private theorem freeze {m : Nat} (s : List E2) :
    ∀ {f : List E2 → E2}, IsMA (m+s.length) f → IsMA m (fun p => f (p ++ s)) := by
  induction m with
  | zero => intro f _; trivial
  | succ m ih =>
    intro f h
    rw [show m+1+s.length=m+s.length+1 by omega] at h
    exact ⟨fun t p hp => h.1 t (p ++ s) (by rw [List.length_append,hp]),ih h.2.1,ih h.2.2⟩

attribute [local irreducible] IsMA

theorem eval_ma {f : List E2 → E2} (hf : IsMA 21 f) : IsMA 21 (eval f) := by
  suffices ∀ bs : List Block, (∀ b ∈ bs, b.bits ≤ 11) →
      IsMA 21 (fun p => (bs.map (term f p)).sum) from
    this blocks fun b hb => (block_bounds b hb).1
  intro bs
  induction bs with
  | nil => intro _; simpa using isMA_const 0 21
  | cons b bs ih =>
    intro h
    have le := h b (by simp)
    have len : 10+b.bits+(11-b.bits)=21 := by omega
    let s : List E2 := bitsF b.src (11-b.bits)
    have a := freeze (m:=10+b.bits) s (f:=f) (by simpa [s,len] using hf)
    have t := (isMA_eqAtF (11-b.bits) b.dst).mul_split (10+b.bits) a
    rw [len] at t
    simp only [List.map_cons,List.sum_cons]
    exact t.add (ih fun d hd => h d (by simp [hd]))

private theorem splitBits {F : Type} [Field F] (i : Nat) : ∀ a b : Nat,
    (bitsF i (a+b) : List F) = bitsF i a ++ bitsF (i / 2^a) b := by
  intro a
  induction a generalizing i with
  | zero => intro; simp [bitsF]
  | succ a ih =>
    intro b
    rw [show a+1+b=a+b+1 by omega,bitsF,bitsF,ih (i/2) b,Nat.div_div_eq_div_mul,← pow_succ']
    rfl

theorem replaceBits {F : Type} [Field F] (i d a b : Nat) :
    (bitsF i a ++ bitsF d b : List F) = bitsF (i%2^a + 2^a*d) (a+b) := by
  have shift : ∀ m n j : Nat, (bitsF (n+2^m*j) m : List F) = bitsF n m := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro n j
      have e : 2^(m+1)*j = 2*(2^m*j) := by ring
      rw [bitsF,bitsF,show (n+2^(m+1)*j)%2=n%2 by omega,
        show (n+2^(m+1)*j)/2=n/2+2^m*j by omega,ih]
  rw [splitBits,shift,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),Nat.zero_add,
    ← shift a (i%2^a) (i/2^a),Nat.mod_add_div]

def copied (i : Nat) (b : Block) :=
  i%1024 + 1024*(i/1024 % 2^b.bits + 2^b.bits*b.src)

private theorem term_cube (f : List E2 → E2) (i : Nat) (hi : i < 2^21)
    (b : Block) (hb : b ∈ blocks) :
    term f (boolPt 21 i) b =
      if i/1024/2^b.bits == b.dst then f (boolPt 21 (copied i b)) else 0 := by
  obtain ⟨le,_,hd⟩ := block_bounds b hb
  have len : 10+b.bits+(11-b.bits)=21 := by omega
  have h : i / 2^(10+b.bits) < 2^(11-b.bits) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add,len]
    exact hi
  have sp := splitBits (F:=E2) i (10+b.bits) (11-b.bits)
  rw [len] at sp
  rw [term, Ty.boolPt_eq_bitsF, sp, List.take_left' (bitsF_length _ _),
    List.drop_left' (bitsF_length _ _), replaceBits, len,eqAtF_bitsF_lt h hd,
    Ty.boolPt_eq_bitsF, pow_add, Nat.mod_mul, ← Nat.div_div_eq_div_mul]
  simp only [show (2:Nat)^10=1024 by decide, copied, Nat.mul_add,← Nat.mul_assoc,
    ← Nat.add_assoc, beq_iff_eq]
  split <;> simp_all [eq_comm]

theorem eval_cube (f : List E2 → E2) (i : Nat) (hi : i < 2^21) :
    eval f (boolPt 21 i) = place (fun j => f (boolPt 21 j)) i := by
  let g := fun b => f (boolPt 21 (copied i b))
  have sub (bs : List Block) (hs : ∀ b ∈ bs, b ∈ blocks) :
      (bs.map (term f (boolPt 21 i))).sum =
        ((bs.filter fun b => i/1024/2^b.bits == b.dst).map g).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons,List.sum_cons,term_cube f i hi b (hs b (by simp)),
        ih (fun d hd => hs d (by simp [hd])),List.filter_cons]
      split <;> simp [g]
  rw [eval,sub blocks (by simp)]
  change ((hits (i/1024)).map g).sum = _
  have v := valid_all ⟨i/1024,by omega⟩
  have len : (hits (i/1024)).length ≤ 1 := v.1
  have hv := v.2.2
  change (if used (i/1024) then _ else back (i/1024) = none) at hv
  by_cases hu : used (i/1024)
  · rw [ite_eq_left hu] at hv
    obtain ⟨j,hj,_⟩ := Option.any_eq_true _ _ |>.mp hv
    cases he : hits (i/1024) with
    | nil => simp [back,he] at hj
    | cons b bs =>
      have hem : bs = [] := by simpa [he] using len
      subst bs
      simp [place,hu,source,back,he,g,copied]
  · rw [ite_eq_right hu] at hv
    cases he : hits (i/1024) with
    | nil => simp [place,hu]
    | cons b bs => simp [back,he] at hv

theorem eval_eq (f : List E2 → E2) (hf : IsMA 21 f) (p : List E2) (hp : p.length = 21) :
    eval f p = ∑ i : Fin (2^21), place (fun j => f (boolPt 21 j)) i * eqPt (boolPt 21 i) p := by
  rw [(eval_ma hf).sum_eq p hp]
  exact sum_congr rfl fun i _ => by rw [eval_cube f i i.isLt]

end Packed674.Columns14
