import OpeningTrace76Run
section
namespace Trial.Entry.Opening.Trace.Draw
open Packed674
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
def bucket (l : Layer) := (2^40 + (sites l) - 1)/(sites l)
def digits (l : Layer) (S : Finset Nat) :=
  univ.filter fun k : Fin (2^40) => k.val * (sites l) / 2^40 ∈ S
theorem digits_card (l : Layer) (S : Finset Nat) : (digits l S).card ≤ S.card * (bucket l) := by
  have pos : 0 < (bucket l) := by cases l <;> decide
  let f : ↥(digits l S) → ↥S × Fin (bucket l) := fun x =>
    (⟨x.val.val * (sites l) / 2^40,(mem_filter.mp x.property).2⟩,
      ⟨x.val.val % (bucket l),Nat.mod_lt _ pos⟩)
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg (fun p => p.1.val) he
    have low := congrArg (fun p => p.2.val) he
    simp only [f] at same low
    apply Subtype.ext
    apply Fin.ext
    generalize x.val.val = a at same low ⊢
    generalize y.val.val = b at same low ⊢
    cases l <;> norm_num [bucket,sites,Layer.idx,Recovered.domains] at same low <;> omega
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f inj
def block (l : Layer) (S : Finset Nat) (n : Nat) :=
  univ.filter fun d : Digest => ∀ j < n, digit40 ⟨d.toArray⟩ j * (sites l) / 2^40 ∈ S
theorem block_card (l : Layer) (S : Finset Nat) (n : Nat) (fit : 5*n ≤ 32) :
    (block l S n).card ≤ (S.card*(bucket l))^n * 256^(32-5*n) := by
  let f : ↥(block l S n) → (Fin n → ↥(digits l S)) × (Fin (32-5*n) → Fin 256) := fun d =>
    (fun j => ⟨digitAt ⟨d.val.toArray⟩ j.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2 _ j.isLt⟩⟩,
      fun j => (d.val[5*n+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 5*n
    · have eq : ∀ j < n, digit40 ⟨x.val.toArray⟩ j = digit40 ⟨y.val.toArray⟩ j :=
        fun j hj => congrArg (fun p => (p.1 ⟨j,hj⟩).val.val) he
      have hw := digits_inj eq k small
      rw [getElem!_pos _ _ (by simpa [ByteArray.size] using hk),getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    · have hw := congrArg (fun p => p.2 ⟨k-5*n,by omega⟩) he
      apply UInt8.toFin_inj.mp
      simpa only [f,Nat.add_sub_of_le (Nat.le_of_not_gt small)] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) n))
def firstBlockAt (l : Layer) (limit : Nat) (S : Finset Nat) :=
  univ.filter fun d : Digest => Wire.ticket d < limit ∧
    ∀ j < 4, digit40 (firstBytes d) j * (sites l) / 2^40 ∈ S
theorem first_card_at (l : Layer) (limit : Nat) (S : Finset Nat) :
    (firstBlockAt l limit S).card ≤ (S.card*(bucket l))^4 * limit * 256^4 := by
  let f : ↥(firstBlockAt l limit S) → ((Fin 4 → ↥(digits l S)) × Fin limit) × (Fin 4 → Fin 256) :=
    fun d => ((fun j => ⟨digitAt (firstBytes d.val) j.val,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp d.property).2.2 _ j.isLt⟩⟩,
      ⟨Wire.ticket d.val,(mem_filter.mp d.property).2.1⟩),fun j => (d.val[28+j.val]'(by omega)).toFin)
  have inj : Function.Injective f := by
    intro x y he
    have eq : ∀ j < 4, digit40 (firstBytes x.val) j = digit40 (firstBytes y.val) j :=
      fun j hj => congrArg (fun p => (p.1.1 ⟨j,hj⟩).val.val) he
    have ticket : Wire.ticket x.val = Wire.ticket y.val := congrArg (fun p => p.1.2.val) he
    apply Subtype.ext
    apply Vector.ext
    intro k hk
    by_cases small : k < 16
    · simpa only [first_get _ _ small] using digits_inj eq k (by omega)
    by_cases fee : k < 24
    · have hw := little_inj _ _ 16 8 ticket (k-16) (by omega)
      rw [show 16+(k-16) = k by omega,getElem!_pos _ _ (by simpa [ByteArray.size] using hk),
        getElem!_pos _ _ (by simpa [ByteArray.size] using hk)] at hw
      exact hw
    by_cases tail : k < 28
    · simpa only [first_tail _ _ (by omega : 24 ≤ k) tail] using digits_inj eq (k-8) (by omega)
    have hw := congrArg (fun p => p.2 ⟨k-28,by omega⟩) he
    apply UInt8.toFin_inj.mp
    simpa only [f,show 28+(k-28) = k by omega] using hw
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (digits_card l S) 4)))
def more (l : Layer) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0,_,ps => .done (decide (bad (ps.take (queries l))))
  | n+1,d,ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ positions l ⟨b.toArray⟩ 6)
def capacity (l : Layer) (m : Nat) : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,k =>
    let used := min 6 ((queries l)-k)
    (m*(bucket l))^used * 256^(32-5*used) * capacity l m n (k+6)
theorem position_mem {l : Layer} {S : Finset Nat} {b : ByteArray} {n k : Nat}
    (h : inside S ((positions l b n).take k)) :
    ∀ j < min n k, digit40 b j * (sites l) / 2^40 ∈ S := by
  intro j hj
  apply h
  have len : (positions l b n).length = n := by simp [positions]
  refine List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take,len]; omega,?_⟩
  simp [List.getElem_take,positions,digit40]
end
end Trial.Entry.Opening.Trace.Draw
end
section
namespace Trial.Entry.Opening.Trace.Draw
open Packed674
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
theorem more_mass (l : Layer) (S : Finset Nat) (n : Nat) (d : Digest) (ps : List Nat) :
    (more l (inside S) n d ps).risk * (2^256)^n ≤
      if inside S (ps.take (queries l)) then (capacity l S.card n ps.length : ℝ≥0) else 0 := by
  induction n generalizing d ps with
  | zero => simp only [more,risk,decide_eq_true_eq,pow_zero,mul_one,capacity,Nat.cast_one,le_refl]
  | succ n ih =>
    rw [more,risk,pow_succ _ n,mul_comm ((2^256 : ℝ≥0)^n),← mul_assoc,div_mul_cancel₀ _ (by norm_num),sum_mul]
    let r := min 6 ((queries l)-ps.length)
    let T := block l S r
    let C : ℝ≥0 := capacity l S.card n (ps.length+6)
    have step (b : Digest) :
        (more l (inside S) n b (ps ++ positions l ⟨b.toArray⟩ 6)).risk * (2^256)^n ≤
        if inside S (ps.take (queries l)) ∧ b ∈ T then C else 0 := by
      apply (ih b _).trans
      rw [List.take_append]
      split
      next h =>
        have left : inside S (ps.take (queries l)) := fun p hp => h _ (List.mem_append_left _ hp)
        have right : inside S ((positions l ⟨b.toArray⟩ 6).take ((queries l)-ps.length)) :=
          fun p hp => h _ (List.mem_append_right _ hp)
        have hb : b ∈ T := mem_filter.mpr ⟨mem_univ _,position_mem right⟩
        rw [ite_eq_left (And.intro left hb)]
        simp [C,positions]
      next => exact zero_le
    split
    next yes =>
      apply (supported_sum T _ C (by simpa only [yes,true_and] using step)).trans
      have card := block_card l S r (by unfold r; omega)
      rw [capacity,Nat.cast_mul]
      exact mul_le_mul_left (by exact_mod_cast card : (T.card : ℝ≥0) ≤
        ((S.card*(bucket l))^r * 256^(32-5*r) : Nat)) C
    next no =>
      apply (sum_le_sum (s := univ) (fun b _ => step b)).trans
      simp [no]
def extra (l : Layer) := if l == .last then 1 else 2
def drawFuture (l : Layer) (S : Finset Nat) (d : Digest) : Future :=
  if Wire.ticket d < ticket l then
    more l (inside S) (extra l) d (positions l (firstBytes d) 4)
  else .done false
def massBound (l : Layer) (m : Nat) :=
  (m * bucket l)^4 * ticket l * 256^4 * capacity l m (extra l) 4
theorem draw_mass (l : Layer) (S : Finset Nat) :
    (∑ a : Digest, (drawFuture l S a).risk) * (2^256)^(extra l) ≤
      (massBound l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card (extra l) 4
  apply le_trans (b := ((firstBlockAt l (ticket l) S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold drawFuture
    split
    next paid =>
      apply (more_mass l S (extra l) a (positions l (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 (queries l) = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ firstBlockAt l (ticket l) S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · rw [massBound,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card_at l (ticket l) S :
      ((firstBlockAt l (ticket l) S).card : ℝ≥0) ≤ ((S.card*bucket l)^4*ticket l*256^4 : Nat)) C
theorem mass_eq (l : Layer) (m : Nat) :
    massBound l m * 2^(64 + 40*queries l) =
      ticket l * (m * bucket l)^queries l * (2^256)^(extra l+1) := by
  cases l <;> norm_num [massBound,capacity,queries,extra] <;> ring
def agreement : Layer → Nat | .first => 119000 | .middle => 9700 | .last => 1022
theorem draw_bound (l : Layer) :
    ticket l * ((agreement l + 20) * bucket l)^queries l * 2^139 ≤
      1895 * 2^(64 + 40*queries l) := by cases l <;> decide +kernel
theorem excess (l : Layer) (m H : Nat) (size : m ≤ agreement l + 20 + H) :
    ticket l * (m * bucket l)^queries l * 2^139 * (agreement l + 20)^queries l ≤
      1895 * 2^(64 + 40*queries l) * (agreement l + 20 + H)^queries l := by
  refine le_trans ?_ (Nat.mul_le_mul (draw_bound l) (Nat.pow_le_pow_left size _))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact le_of_eq (by ring)
theorem mass_price (l : Layer) (m H : Nat)
    (size : m ≤ agreement l + 20 + H) :
    let a := agreement l + 20
    massBound l m * 2^139 * a^queries l ≤
      1895 * (2^256)^(extra l+1) * (a+H)^queries l := by
  dsimp only
  have h := excess l m H size
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(64+40*queries l) by positivity)
  have he := mass_eq l m
  generalize agreement l + 20 = a at *
  calc
    _ = massBound l m * 2^(64+40*queries l) * 2^139 * a^queries l := by ring
    _ = ticket l * (m*bucket l)^queries l * 2^139 * a^queries l *
          (2^256)^(extra l+1) := by rw [he]; ring
    _ ≤ _ := (Nat.mul_le_mul_right ((2^256)^(extra l+1)) h).trans (le_of_eq (by ring))
end
end Trial.Entry.Opening.Trace.Draw
end
section
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
inductive Linked (l : Layer) (root : Digest) (L : Log) : Nat → Digest → Prop
  | top : Linked l root L 1 root
  | left {i a b h} : (pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i) a
  | right {i a b h} : (pair l i a b, h) ∈ L → Linked l root L i h →
      Linked l root L (2*i+1) b
theorem Linked.positive {l : Layer} {L : Log} {root d : Digest} {i : Nat}
    (h : Linked l root L i d) : 0 < i := by
  induction h <;> omega
def Valid (l : Layer) (root : Digest) (L : Log) (xs : Live) :=
  ∀ x ∈ xs, Linked l root L x.1 x.2
variable {l : Layer} {root : Digest} {L : Log} {i : Nat} {d : Digest} {xs ys : Live}
theorem insert_valid (e : Layer.insert i d xs = some ys) (v : Valid l root L ys) :
    Linked l root L i d ∧ Valid l root L xs := by
  induction xs generalizing ys with
  | nil => simp [Layer.insert] at e; subst ys; exact ⟨v (i,d) (.head _), by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    rw [Layer.insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _),fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h => cases e; subst j; rw [beq_iff_eq.mp h]; exact ⟨v _ (.head _),v⟩
        · contradiction
    cases he : Layer.insert i d xs with
    | none => simp [he] at e
    | some zs =>
      simp [he] at e
      subst ys
      obtain ⟨hd,hxs⟩ := ih he (fun x hx => v x (.tail _ hx))
      refine ⟨hd, ?_⟩
      intro x hx
      cases hx with
      | head => exact v _ (.head _)
      | tail _ h => exact hxs _ h
theorem sibling_valid {w j k k' : Nat} {buf : ByteArray}
    (e : sibling w j xs buf k = some (d,ys,k'))
    (v : Valid l root L ys) (h : Linked l root L j d) : Valid l root L xs := by
  match xs with
  | [] => simp [Valid]
  | (u,a)::rest =>
    by_cases hj : u = j
    · subst u
      simp [sibling] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [Valid,h] at v ⊢
      exact v
    · simp [sibling,hj,guard] at e
      split at e <;> simp_all
theorem ascend_valid {buf : ByteArray} {n k stop : Nat}
    (e : (ascend l root buf n xs k).runLog L = some (some stop)) :
    Valid l root L xs := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend,OProg.runLog] at e
  | succ n ih =>
    match xs with
    | [] => simp [Valid]
    | (i,d)::rest =>
      rw [ascend] at e
      split at e
      · next hi =>
        simp [OProg.runLog] at e
        obtain ⟨⟨rfl,rfl⟩,_⟩ := e
        subst i
        simp [Valid, Linked.top]
      dsimp only at e
      split at e
      · simp [OProg.runLog] at e
      next s tail k' hs =>
        obtain ⟨h,hh,hr⟩ := query_inv e
        split at hr
        · simp [OProg.runLog] at hr
        next zs hz =>
          obtain ⟨hp,ht⟩ := insert_valid hz (ih hr)
          have pair : Linked l root L i d ∧
              Linked l root L (if i % 2 == 0 then i+1 else i-1) s := by
            split at hh <;> rename_i hm
            · simp [hm]; simp at hm
              convert And.intro (Linked.left hh hp) (Linked.right hh hp) using 2 <;> omega
            · simp [hm]; simp at hm
              convert And.intro (Linked.right hh hp) (Linked.left hh hp) using 2 <;> omega
          have hv := sibling_valid hs ht pair.2
          simp [Valid,pair.1] at hv ⊢
          exact hv
end Trial.Entry.Opening.Trace.Auth
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 10000
def payloadSize (l : Layer) := if l == .first then 224 else 256
def payload (l : Layer) (row : ByteArray) := row.extract 0 (payloadSize l)
def expandPayload (l : Layer) (q : ByteArray) := q ++ Transport.zeros (256 - payloadSize l)
def ValidRow (l : Layer) (row : ByteArray) : Prop :=
  row.size = 256 ∧ expandPayload l (payload l row) = row
theorem payload_size (l : Layer) {row : ByteArray} (hs : row.size = 256) :
    (payload l row).size = payloadSize l := by
  rw [payload,ByteArray.size_extract,hs]; cases l <;> decide
def Opened (l : Layer) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < sites l ∧ ValidRow l row ∧ ∃ d, (payload l row ++ header l (leaf l p),d) ∈ L ∧
    Linked l root L (leaf l p) d
theorem row12_valid {c t : Cursor} {row : ByteArray} (h : row12 c = some (row,t)) :
    Columns14.Reader.row14 c = some (row,t) ∧ ValidRow .first row := by
  unfold row12 at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨r,u⟩,read,_,ok,ret⟩ := h
  change some (r,u) = some (row,t) at ret
  cases ret
  exact ⟨read,Columns14.Reader.row14_valid read⟩
inductive Evidence (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence l root L cs poly [] c rows rows
  | step {p ps c rows out x row c'} :
      (l.point p).runLog L = some x →
      readRow l cs poly x c = some (row,c') →
      Opened l root L p row →
      Evidence l root L cs poly ps c' (collect l cs x row rows) out →
      Evidence l root L cs poly (p::ps) c rows out
theorem read_trial_row {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then Columns14.Reader.row14 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) := by
  split at h
  · next he =>
    have : l = .first := beq_iff_eq.mp he
    subst l
    have hv : Layer.first.ValidRow row := Columns14.Reader.row14_valid h
    simp [Columns14.Reader.row14,guard] at h
    split at h <;> simp_all
    split at h <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    simp_all [Packed674.Wire.readRow,guard]
  · exact h
theorem read_row {l : Layer} {cs : Pairs} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then row12 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) ∧ ValidRow l row := by
  cases l
  · obtain ⟨hr,valid⟩ := row12_valid h
    exact ⟨read_trial_row (l := .first) hr,valid⟩
  · exact ⟨h,readRow_size (l := .middle) h⟩
  · exact ⟨h,readRow_size (l := .last) h⟩
theorem trialOpenRows_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),c')) :
    Valid l root L live ∧ Evidence l root L cs poly ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · next hp =>
      obtain ⟨x,hx,hr⟩ := bind_inv e
      split at hr
      · simp [OProg.runLog] at hr
      next row cur hrow =>
        obtain ⟨d,hd,hs⟩ := Layer.query_inv hr
        split at hs
        · simp [OProg.runLog] at hs
        next ys hy =>
          obtain ⟨v,ev⟩ := ih hs
          obtain ⟨hl,vl⟩ := insert_valid hy v
          obtain ⟨hrow,valid⟩ := read_row hrow
          exact ⟨vl,.step hx hrow ⟨hp,valid,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
theorem rows_state {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨a,b,k⟩ := ih hs
          obtain ⟨f,g⟩ := readRow_state (read_row hrow).1
          exact ⟨a.trans f,b.trans g,k⟩
    · cases e
end Trial.Entry.Opening.Trace.Auth
end
end
