import ProjectedCode
import Lvm6RingMap
import Subfield32Wok
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
namespace Lvm6.ProjectedPack
open LeanVM.Parameters Finset
noncomputable section
set_option maxHeartbeats 750000
theorem g_ne:g≠0:=by decide +kernel
def α:E2:=⟨0,g⁻¹⟩
def μ:K:=g⁻¹ * g⁻¹
def pair (a b:K):E2:=⟨a,g⁻¹*b⟩
def convert (x:E2):K × K:=(x.re,g*x.im)
@[simp] theorem convert_pair (a b:K):convert (pair a b)=(a,b):=by
  simp [convert,pair,g_ne]
@[simp] theorem pair_convert (x:E2):pair (convert x).1 (convert x).2=x:=by
  simp [convert,pair,g_ne]
theorem pair_lin (a b:K) :
    pair a b=algebraMap K E2 a + α * algebraMap K E2 b:=by
  change pair a b=(⟨a,0⟩:E2) + α * (⟨b,0⟩:E2)
  apply QuadraticAlgebra.ext <;> simp [pair,α]
theorem mul_alpha (a b:K):α * pair a b=pair (b*μ) (a+b):=by
  apply QuadraticAlgebra.ext
  · simp only [α,pair,Lvm.Quad.re_mul,zero_mul,zero_add,μ]
    ring
  · simp only [α,pair,Lvm.Quad.im_mul,zero_mul,zero_add]
    rw [mul_inv_cancel₀ g_ne,one_mul,mul_add]
theorem conjugate (a b:K):star (pair a b)=pair (a+b) b:=by
  simp [pair,QuadraticAlgebra.star_mk,CharTwo.neg_eq,g_ne]
theorem pair_trace (a b:K):pair a b + star (pair a b)=algebraMap K E2 b:=by
  rw [conjugate]
  change _=(⟨b,0⟩:E2)
  apply QuadraticAlgebra.ext <;>
    simp [pair,CharTwo.add_cancel_left,CharTwo.add_self_eq_zero]
def v (e o:E2):=o + α * e
def u (e o:E2):=e + v e o
theorem pair_inner (a b:K) (e o:E2) :
    pair a b * u e o + star (pair a b) * v e o =
      algebraMap K E2 a * e + algebraMap K E2 b * o:=by
  rw [u,mul_add,add_assoc,← add_mul,pair_trace,pair_lin,v]
  have h:(2:E2)=0:=CharP.cast_eq_zero E2 2
  linear_combination (α * algebraMap K E2 b * e) * h
abbrev Physical:=Fin 64→K
abbrev Packed:=Fin 16→E2
abbrev Weights:=Fin 64→E2
def slot (i:Fin 16) (b:Fin 2):Fin 64 :=
  ⟨(if i.val=7 then 32 else 2*i.val) + b.val,by split <;> omega⟩
def selected (s:Fin 64):=(s.val < 32∧s.val≠14∧s.val≠15) ∨
    s.val=32∨s.val=33
instance (s:Fin 64):Decidable (selected s):=by unfold selected; infer_instance
def which (s:Fin 64):Fin 16 :=
  ⟨if s.val≥32 then 7 else s.val/2,by split <;> omega⟩
def part (s:Fin 64):Fin 2:=⟨s.val % 2,by omega⟩
theorem slot_spec : ∀ i b,selected (slot i b)∧which (slot i b)=i∧part (slot i b)=b :=
  by decide +kernel
theorem slot_which : ∀ s,selected s→slot (which s) (part s)=s:=by decide +kernel
def gather (x:Physical):Packed:=fun i => pair (x (slot i 0)) (x (slot i 1))
def limb (z:E2) (b:Fin 2):K:=if b.val=0 then (convert z).1 else (convert z).2
def scatter (x:Packed):Physical :=
  fun s => if selected s then limb (x (which s)) (part s) else 0
theorem scatter_slot (x:Packed) (i:Fin 16) (b:Fin 2) :
    scatter x (slot i b)=limb (x i) b:=by
  obtain ⟨hs,hw,hb⟩:=slot_spec i b
  simp [scatter,hs,hw,hb]
@[simp] theorem gather_scatter (x:Packed):gather (scatter x)=x:=by
  funext i
  rw [gather,scatter_slot,scatter_slot]
  exact pair_convert _
theorem scatter_gather (x:Physical) (h : ∀ s,¬selected s→x s=0) :
    scatter (gather x)=x:=by
  funext s
  by_cases hs:selected s
  · have hslot:=slot_which s hs
    generalize which s=i,part s=b at *
    rw [← hslot,scatter_slot]
    fin_cases b <;> simp [gather,limb]
  · simp [scatter,hs,h s hs]
def raw (x:Physical) (w:Weights):E2 := ∑ j,algebraMap K E2 (x j) * w j
def first (w:Weights):Packed:=fun i => u (w (slot i 0)) (w (slot i 1))
def second (w:Weights):Packed:=fun i => star (v (w (slot i 0)) (w (slot i 1)))
def inner (x w:Packed):E2 := ∑ i,x i * w i
theorem row_identity (x:Packed) (w:Weights) :
    raw (scatter x) w=inner x (first w) + star (inner x (second w)):=by
  let p:=fun b:Fin 16 × Fin 2 => slot b.1 b.2
  have hi:Function.Injective p:=by
    have h:Function.LeftInverse (fun s => (which s,part s)) p :=
      fun b => Prod.ext (slot_spec b.1 b.2).2.1 (slot_spec b.1 b.2).2.2
    exact h.injective
  have hzero : ∀ s∈(univ:Finset (Fin 64)),s∉univ.image p →
      algebraMap K E2 (scatter x s) * w s=0:=by
    intro s _ hs
    have h : ¬ selected s :=
      fun h => hs (mem_image.mpr ⟨(which s,part s),mem_univ _,slot_which s h⟩)
    simp [scatter,h]
  unfold raw inner
  rw [← sum_subset (subset_univ _) hzero,sum_image hi.injOn,Fintype.sum_prod_type,
      star_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [Fin.sum_univ_two,p,scatter_slot,first,second,star_mul,star_star]
  rw [mul_comm (v _ _)]
  generalize x i=z
  conv => rhs; rw [← pair_convert z,pair_inner]
  rfl
abbrev Message:=Fin 16→Fin 65536→E2
abbrev Witness:=Fin 64→Fin 65536→K
abbrev WeightTable:=Fin 65536→Weights
def restore (x:Message):Witness:=fun j r => scatter (fun i => x i r) j
def pack (m:Witness):Message:=fun i r => gather (fun j => m j r) i
@[simp] theorem pack_restore (x:Message):pack (restore x)=x:=by
  funext i r
  exact congrFun (gather_scatter (fun i => x i r)) i
def front (m:Witness) (w:WeightTable) := ∑ r,raw (fun s => m s r) (w r)
def claim (x:Message) (a:Fin 65536→Packed) :=
  ∑ r,inner (fun i => x i r) (a r)
def mixed (w:WeightTable) (η:E2):Fin 65536→Packed :=
  fun r i => first (w r) i + η * second (w r) i
def target (σ y η:E2):=y + η * star (σ + y)
theorem front_eq (x:Message) (w:WeightTable) :
    front (restore x) w=claim x (first ∘ w) + star (claim x (second ∘ w)):=by
  simp only [front,restore,claim,Function.comp_apply,row_identity,sum_add_distrib,star_sum]
theorem mixed_eq (x:Message) (w:WeightTable) (η:E2) :
    claim x (mixed w η)=claim x (first ∘ w) + η * claim x (second ∘ w):=by
  simp only [claim,inner,mixed,Function.comp_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
theorem pack_honest (x:Message) (w:WeightTable) (η:E2) :
    claim x (mixed w η)=target (front (restore x) w) (claim x (first ∘ w)) η:=by
  rw [mixed_eq,target,front_eq,add_comm (claim x _) (star (claim x _)),CharTwo.add_cancel_right,star_star]
theorem two_challenges {x:Message} {w:WeightTable} {σ y η θ:E2}
    (he:claim x (mixed w η)=target σ y η)
    (ht:claim x (mixed w θ)=target σ y θ) (hne:η≠θ) :
    front (restore x) w=σ∧claim x (first ∘ w)=y:=by
  rw [mixed_eq,target] at he ht
  have hm:(η - θ) * (claim x (second ∘ w) - star (σ + y))=0:=by
    linear_combination he - ht
  have h₂:=sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne))
  rw [h₂] at he
  have h₁:=add_right_cancel he
  rw [front_eq,h₂,star_star,h₁,add_comm (a:=σ),CharTwo.add_cancel_left]
  exact ⟨rfl,rfl⟩
def bad (w:WeightTable) (σ y:E2) (x:Message):Finset E2 :=
  univ.filter fun η => claim x (mixed w η)=target σ y η ∧
    ¬ (front (restore x) w=σ∧claim x (first ∘ w)=y)
theorem bad_card (w:WeightTable) (σ y:E2) (x:Message) :
    (bad w σ y x).card≤1:=by
  refine card_le_one.mpr ?_
  intro η he θ ht
  have h:=(mem_filter.mp he).2
  exact by_contra fun hn => h.2 (two_challenges h.1 (mem_filter.mp ht).2.1 hn)
theorem pack_sound {w:WeightTable} {σ y η:E2} {S:Finset Message}
    (hg:η∉S.biUnion (bad w σ y)) {x:Message} (hx:x∈S)
    (he:claim x (mixed w η)=target σ y η) :
    front (restore x) w=σ∧claim x (first ∘ w)=y:=by
  by_contra hf
  exact hg (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he,hf⟩⟩)
theorem pack_count (w:WeightTable) (σ y:E2) (S:Finset Message) :
    (S.biUnion (bad w σ y)).card≤S.card:=by
  have h:=card_biUnion_le_card_mul S (bad w σ y) 1 (fun x _ => bad_card w σ y x)
  simpa only [mul_one] using h
def frob:K →+* K:=iterateFrobenius K 2 32
def H:Subfield K:=frob.eqLocusField (RingHom.id K)
instance:Fintype H:=Fintype.ofFinite _
theorem mem_H {a:K}:a∈H↔frob a=a:=Iff.rfl
theorem invol (a:K):frob (frob a)=a:=by
  simp only [frob,iterateFrobenius_def]
  rw [← pow_mul,← pow_add,show 32+32=64 by decide,← BF64.card_bf64,FiniteField.pow_card]
theorem distinct:g≠frob g:=by
  intro h
  have h':(0:Fin 64)=32:=Lvm6.Ring.g_conj_injective (by
    change g ^ (2^0)=g ^ (2^32)
    simpa [frob,iterateFrobenius_def] using h)
  exact absurd h' (by decide)
def high (a:K):H:=⟨(a - frob a)/(g - frob g),by
  rw [mem_H,map_div₀,map_sub,map_sub,invol,invol,← neg_sub,← neg_sub g,neg_div_neg_eq]⟩
def low (a:K):H:=⟨a - g * high a,by
  rw [mem_H,map_sub,map_mul,mem_H.mp (high a).property]
  have h:(g - frob g) * (high a:K)=a - frob a :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr distinct)
  linear_combination h⟩
def join (a b:H):=(a:K) + g * (b:K)
@[simp] theorem join_split (x:K):join (low x) (high x)=x:=sub_add_cancel _ _
@[simp] theorem high_join (a b:H):high (join a b)=b:=by
  apply Subtype.ext
  change (join a b - frob (join a b))/(g - frob g)=b
  rw [div_eq_iff (sub_ne_zero.mpr distinct),join,map_add,map_mul,
    mem_H.mp a.property,mem_H.mp b.property]
  ring
@[simp] theorem low_join (a b:H):low (join a b)=a:=by
  apply Subtype.ext
  change join a b - g * (high (join a b):K)=a
  rw [high_join,join,add_sub_cancel_right]
def splitEquiv:K ≃ H × H where
  toFun z:=(low z,high z)
  invFun x:=join x.1 x.2
  left_inv:=join_split
  right_inv _:=Prod.ext (low_join _ _) (high_join _ _)
theorem card_H:Fintype.card H=2^32:=by
  have h:=Fintype.card_congr splitEquiv
  rw [Fintype.card_prod,BF64.card_bf64] at h
  nlinarith
theorem narrow (x:K):high x=0↔x∈H:=by
  rw [mem_H,← Subtype.val_inj]
  change (x - frob x)/(g - frob g)=0↔_
  rw [div_eq_zero_iff,sub_eq_zero,or_iff_left (sub_ne_zero.mpr distinct),eq_comm]
def digit (x:K) (t:Fin 2):H:=if t.val=0 then low x else high x
theorem digit_zero (t:Fin 2):digit 0 t=0:=by
  have h:join 0 0=0:=by simp [join]
  rw [← h,digit,low_join,high_join,ite_self]
def coord:E2 ≃ (Fin 4→H) where
  toFun z c:=digit (limb z ⟨c.val/2,by omega⟩) ⟨c.val%2,by omega⟩
  invFun f:=pair (join (f 0) (f 1)) (join (f 2) (f 3))
  left_inv z:=by
    change pair (join (low (convert z).1) (high (convert z).1))
        (join (low (convert z).2) (high (convert z).2))=z
    rw [join_split,join_split,pair_convert]
  right_inv f:=by
    funext c
    fin_cases c <;> simp [digit,limb,convert_pair]
def sublane (s:Fin 64) (t:Fin 2):Option (Fin 47) :=
  if h:s.val < 13 then some ⟨2*s.val+t.val,by omega⟩
  else if h:22≤s.val∧s.val < 32 then some ⟨2*(s.val-9)+t.val,by omega⟩
  else if s.val=32∧t.val=0 then some 46 else none
def physical (l:Fin 47):Fin 64 :=
  ⟨if l.val < 26 then l.val/2 else l.val/2+9,by split <;> omega⟩
def source (i:Fin 16) (c:Fin 4):Option (Fin 47) :=
  sublane (slot i ⟨c.val/2,by omega⟩) ⟨c.val%2,by omega⟩
def position (l:Fin 47):Fin 16 × Fin 4 :=
  (which (physical l),⟨2*(physical l).val%4+l.val%2,by omega⟩)
theorem source_position : ∀ l,source (position l).1 (position l).2=some l:=by
  decide +kernel
theorem position_source : ∀ i c,
    (source i c).map position=if (source i c).isSome then some (i,c) else none:=by
  decide +kernel
abbrev Compact:=Fin 47→H
def expand (a:Compact):Packed:=fun i =>
  coord.symm fun c => ((source i c).map a).getD 0
def compress (x:Packed):Compact:=fun l => coord (x (position l).1) (position l).2
def admissible (x:Packed) := ∀ i c,source i c=none→coord (x i) c=0
theorem expand_admissible (a:Compact):admissible (expand a):=by
  intro i c h
  simp [expand,h]
@[simp] theorem compress_expand (a:Compact):compress (expand a)=a:=by
  funext l
  simp [compress,expand,source_position]
theorem expand_compress {x:Packed} (h:admissible x):expand (compress x)=x:=by
  funext i
  apply coord.injective
  funext c
  simp only [expand,Equiv.apply_symm_apply]
  cases hsc:source i c with
  | none => exact (h i c hsc).symm
  | some l =>
    have hp:=position_source i c
    simp [hsc] at hp
    simp [compress,hp]
theorem source_coord (x:Packed) (i:Fin 16) (c:Fin 4) :
    coord (x i) c=digit (scatter x (slot i ⟨c.val/2,by omega⟩)) ⟨c.val%2,by omega⟩:=by
  rw [scatter_slot]
  rfl
theorem absent (s:Fin 64) (hs : ¬selected s) : ∀ t,sublane s t=none:=by
  revert s
  exact by decide +kernel
theorem scatter_digits (a:Compact) (s:Fin 64) (t:Fin 2) :
    digit (scatter (expand a) s) t=((sublane s t).map a).getD 0:=by
  by_cases hs:selected s
  · have hslot:=slot_which s hs
    generalize which s=i,part s=b at *
    rw [← hslot]
    let c:Fin 4:=⟨2*b.val+t.val,by omega⟩
    have h₁:(⟨c.val/2,by omega⟩:Fin 2)=b:=Fin.ext (by dsimp [c];omega)
    have h₂:(⟨c.val%2,by omega⟩:Fin 2)=t:=Fin.ext (by dsimp [c];omega)
    have he:=source_coord (expand a) i c
    simp only [expand,Equiv.apply_symm_apply,source,h₁,h₂] at he
    exact he.symm
  · simp [scatter,hs,absent s hs,digit_zero]
def live (s:Fin 64):=s.val < 13∨22≤s.val∧s.val≤32
def legal (x:Physical):=(∀ s,¬live s→x s=0)∧x 32∈H
theorem legal_scatter {x:Packed} (hx:admissible x):legal (scatter x):=by
  rw [← expand_compress hx]
  constructor
  · intro s hs
    have he : ∀ t,sublane s t=none:=by
      unfold live at hs
      intro t
      unfold sublane
      split_ifs <;> first | rfl | omega
    have hz (t:Fin 2):digit (scatter (expand (compress x)) s) t=0:=by
      rw [scatter_digits,he]
      rfl
    exact splitEquiv.injective (Prod.ext ((hz 0).trans (digit_zero 0).symm)
      ((hz 1).trans (digit_zero 1).symm))
  · rw [← narrow]
    exact (scatter_digits (compress x) 32 1).trans rfl
theorem live_selected : ∀ s,live s→selected s:=by
  unfold live
  decide +kernel
theorem legal_roundtrip {x:Physical} (hx:legal x):scatter (gather x)=x :=
  scatter_gather x fun s hs => hx.1 s fun hl => hs (live_selected s hl)
theorem legal_admissible {x:Physical} (hx:legal x):admissible (gather x):=by
  intro i c hc
  rw [source_coord,legal_roundtrip hx]
  unfold source at hc
  generalize slot i ⟨c.val/2,by omega⟩=s,(⟨c.val%2,by omega⟩:Fin 2)=t at *
  by_cases hs:live s
  · have h : ∀ s t,live s→sublane s t=none→s=32∧t=1:=by
      unfold live
      decide +kernel
    obtain ⟨rfl,rfl⟩:=h s t hs hc
    exact (narrow _).mpr hx.2
  · rw [hx.1 s hs,digit_zero]
structure Wire where
  wide:Fin 23→K
  narrow:Fin (2^32)
namespace Wire
def payload (p:Wire) (j:Fin 24):K :=
  if h:j.val < 23 then p.wide ⟨j.val,h⟩ else Subfield32.point p.narrow.val
def row (p:Wire) (s:Fin 64):K :=
  if h:s.val < 13 then p.wide ⟨s.val,by omega⟩
  else if h:22≤s.val∧s.val < 32 then p.wide ⟨s.val-9,by omega⟩
  else if s.val=32 then Subfield32.point p.narrow.val else 0
def packed (p:Wire):Packed:=gather p.row
def compact (p:Wire):Compact:=compress p.packed
theorem payload_injective:Function.Injective payload:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hw:a=c:=by
    funext i
    have he:=congrFun h ⟨i.val,by omega⟩
    simpa [payload,i.isLt] using he
  have hn:b=d :=
    Fin.ext (Subfield32.point_injOn (by exact lt_of_lt_of_le b.isLt (by decide:2^32≤2^64))
      (by exact lt_of_lt_of_le d.isLt (by decide:2^32≤2^64)) (congrFun h 23))
  rw [hw,hn]
theorem payload_row (p:Wire) (j:Fin 24) :
    p.payload j=p.row ⟨if j.val < 13 then j.val else j.val+9,by split <;> omega⟩:=by
  unfold payload row
  dsimp only
  split_ifs <;> first | rfl | omega
end Wire
open ProjectedCode
abbrev Outer:=Rows H (2^22) 65536
abbrev Partial:=Fin (2^22)→Option Packed
abbrev Valid (R:Outer):=Scalar R 211977 940 84121
def encode (R:Outer):Message→Fin (2^22)→Packed:=extend R coord 16
def enc47 (R:Outer) (a:Fin 65536→Compact) (j:Fin (2^22)):Compact :=
  fun l => R j (fun r => a r l)
def from47 (a:Fin 65536→Compact):Message :=
  fun i r => expand (a r) i
def to47 (x:Message):Fin 65536→Compact :=
  fun r => compress (fun i => x i r)
theorem encode47 (R:Outer) (a:Fin 65536→Compact) (j:Fin (2^22)) :
    encode R (from47 a) j=expand (enc47 R a j):=by
  funext i
  apply coord.injective
  funext c
  simp only [encode,extend,from47,expand,Equiv.apply_symm_apply]
  cases hs:source i c with
  | none => exact map_zero (R j)
  | some l => rfl
@[simp] theorem to_from47 (a:Fin 65536→Compact):to47 (from47 a)=a:=by
  funext r
  exact compress_expand (a r)
theorem admissible_of_agreement {R:Outer} (hr:Valid R) {x:Message} {Y:Partial}
    (hy : ∀ j v,Y j=some v→admissible v)
    (hx:84121 < (support (encode R) x Y).card) (r:Fin 65536) :
    admissible (fun i => x i r):=by
  intro i c hc
  let a:=fun r => coord (x i r) c
  have ha:a=0:=by
    by_contra hn
    apply hx.not_ge
    refine (card_le_card ?_).trans (hr.zeros a hn)
    intro j hj
    have hcol:=hy j (encode R x j) (mem_filter.mp hj).2.symm i c hc
    simp only [encode,extend,Equiv.apply_symm_apply] at hcol
    exact mem_filter.mpr ⟨mem_univ _,hcol⟩
  exact congrFun ha r
theorem recover {R:Outer} (hr:Valid R) {Y:Partial}
    (hy : ∀ j v,Y j=some v→admissible v)
    {x:Message} (hx:211977≤(support (encode R) x Y).card) :
    from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
    (∀ j,encode R x j=expand (enc47 R (to47 x) j)):=by
  have hg:=admissible_of_agreement hr hy (x:=x)
    (lt_of_lt_of_le (by decide:84121 < 211977) hx)
  have he:from47 (to47 x)=x:=by
    funext i r
    exact congrFun (expand_compress (hg r)) i
  refine ⟨he,fun r => legal_scatter (hg r),?_⟩
  intro j
  rw [← encode47,he]
theorem outer_bound {R:Outer} (hr:Valid R) {Y:Partial} (S:Finset Message)
    (hs : ∀ x∈S,211977≤(support (encode R) x Y).card) :
    S.card≤940 :=
  (ProjectedCode.outer card_H hr coord 16).card_le Y S hs
theorem outer_transfer {R:Outer} (hr:Valid R) {Y:Partial}
    (hy : ∀ j v,Y j=some v→admissible v)
    (S:Finset Message) (hs : ∀ x∈S,211977≤(support (encode R) x Y).card)
    (w:WeightTable) (σ y:E2) :
    (S.biUnion (bad w σ y)).card≤940 ∧
    ∀ η∉S.biUnion (bad w σ y),∀ x∈S,claim x (mixed w η)=target σ y η →
      from47 (to47 x)=x∧(∀ r,legal (fun s => restore x s r)) ∧
        front (restore x) w=σ∧claim x (first ∘ w)=y:=by
  refine ⟨(pack_count w σ y S).trans (outer_bound hr S hs),?_⟩
  intro η hη x hx he
  have h:=recover hr hy (hs x hx)
  exact ⟨h.1,h.2.1,pack_sound hη hx he⟩
end
end Lvm6.ProjectedPack
