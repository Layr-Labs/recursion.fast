import PackedBands
import PackedBundle0312
import PackedBundle0315
import PackedBundle0318
import Subfield32Frame
import Subfield32NTT
import PackedDomainLog
import Batteries.Tactic.OpenPrivate

section ScopePackedMarked


namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
open DensePrefix
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
noncomputable section

def domainSize (l : Fin 3) : Nat := if l = 0 then 6553600 else if l = 1 then 3407872 else 2359296
abbrev Position (l : Fin 3) := Fin (domainSize l)
def agreement (l : Fin 3) : Nat := if l = 0 then 136500 else if l = 1 then 11500 else 1010
def listBits (l : Fin 3) : Nat := if l = 0 then 65 else if l = 1 then 66 else 70
/-- One witness on the full sequence of sampled positions. The common
support contains no repeated field point. Each label marks exactly the
required number of rows, and all its lanes agree on every marked row. -/
def MarkedFamily {l : Fin 3} (x : Position l → Word) : Prop :=
  ∃ m ≤ 6, ∃ P : Fin (2^listBits l + 1) ↪ Tup E2 m, ∃ W : Wd E2 (domainSize l) m,
    ∃ D : Finset (Position l), ∃ marks : Fin (2^listBits l + 1) → Finset (Position l),
      Set.InjOn x ↑D ∧ ∀ t, DegLE (Packed674.Recovery.degree l) (P t) ∧
        marks t ⊆ D ∧ (marks t).card = agreement l ∧
        ∀ i ∈ marks t, ∀ b, (P t b).eval (algebraMap K E2 (wK (x i))) = W b i
/-- Two distinct tuples differ in at least one lane. On the common
agreement set this lane difference vanishes at distinct field points. -/
theorem tuple_overlap {ι : Type} {m d : Nat} {P Q : Tup E2 m}
    (x : ι → E2) (S : Finset ι) (inj : Set.InjOn x ↑S)
    (hp : DegLE d P) (hq : DegLE d Q) (ne : P ≠ Q)
    (same : ∀ i ∈ S, ∀ b, (P b).eval (x i) = (Q b).eval (x i)) :
    S.card ≤ d := by
  have sep : ∃ b, P b ≠ Q b := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨b,hb⟩ := sep
  have roots : S.image x ⊆ (P b - Q b).roots.toFinset := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots (sub_ne_zero.mpr hb)).mpr
    change (P b - Q b).eval (x i) = 0
    rw [eval_sub,same i hi b,sub_self]
  rw [← card_image_of_injOn inj]
  exact (card_le_card roots).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le _ _).trans (max_le (hp b) (hq b)))))

def embed : Word ↪ E2 where
  toFun w := algebraMap K E2 (wK w)
  inj' := fun _ _ h => wK_inj.mp ((algebraMap K E2).injective h)

abbrev Label (l : Fin 3) := Fin (2^listBits l+1)

/-- The marked witness permits any sublist chosen after inspecting the
domain. All shared marks lie in the kernel of every lane vector. Different
pairs can use different lane vectors to separate their polynomials. -/
theorem MarkedFamily.shared {l : Fin 3} {x : Position l → Word} (h : MarkedFamily x) :
    ∃ D : Finset (Position l), ∃ raw : Label l → Finset (Position l),
      Set.InjOn x ↑D ∧ (∀ t, raw t ⊆ D) ∧ (∀ t, (raw t).card = agreement l) ∧
      (∀ a b, a ≠ b → (raw a ∩ raw b).card ≤ Packed674.Recovery.degree l) ∧
      ∀ {A : Type} (e : A ↪ Label l),
        ∃ U : RSSpace E2 A (Packed674.Recovery.degree l + 1), rsSeparate U ∧
          ∀ j a c, j ∈ raw (e a) → j ∈ raw (e c) →
            U ≤ LinearMap.ker (rsRow (Packed674.Recovery.degree l + 1) (embed (x j)) a c) := by
  obtain ⟨m,_,P,W,D,raw,inj,rows⟩ := h
  refine ⟨D,raw,inj,fun t => (rows t).2.1,fun t => (rows t).2.2.1,?_,?_⟩
  · intro t u ne
    refine tuple_overlap (fun i => embed (x i)) _ ?_
      (rows t).1 (rows u).1 (fun eq => ne (P.injective eq)) ?_
    · intro i hi j hj eq
      exact inj ((rows t).2.1 (mem_inter.mp hi).1) ((rows t).2.1 (mem_inter.mp hj).1)
        (embed.injective eq)
    · intro i hi b
      obtain ⟨ht,hu⟩ := mem_inter.mp hi
      exact ((rows t).2.2.2 i ht b).trans ((rows u).2.2.2 i hu b).symm
  intro A e
  let lane (b : Fin m → Bool) (a : A) : degreeLT E2 (Packed674.Recovery.degree l+1) :=
    ⟨P (e a) b,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le ((rows (e a)).1 b)))⟩
  refine ⟨Submodule.span E2 (Set.range lane),?_,?_⟩
  · intro a c ne
    by_contra absent
    apply ne
    apply e.injective
    apply P.injective
    funext b
    have eq : lane b a = lane b c := of_not_not fun hne =>
      absent ⟨lane b,Submodule.subset_span (Set.mem_range_self b),hne⟩
    exact congrArg Subtype.val eq
  · intro j a c ha hc
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (P (e a) b).eval (embed (x j)) - (P (e c) b).eval (embed (x j)) = 0
    exact sub_eq_zero.mpr (((rows (e a)).2.2.2 j ha b).trans ((rows (e c)).2.2.2 j hc b).symm)
def power (l : Fin 3) : Nat := if l = 0 then 7 else if l = 1 then 4 else 3

def retained (l : Fin 3) : Nat := if l = 0 then 1306681 else if l = 1 then 32288820 else 39650933

def allowance (l : Fin 3) : ℝ :=
  ((if l = 0 then 50 else if l = 1 then 83 else 114 : Nat) : ℝ) / 1000

def initialWidth (l : Fin 3) : Nat :=
  (domainSize l * (Packed674.Recovery.degree l + 1) + agreement l - 1) / agreement l

def Witnessed (l : Fin 3) (x : Position l → Word) : Prop :=
  ∃ P q, Witness embed x P q (Packed674.Recovery.degree l) (agreement l) (retained l)
    (allowance l * ((Packed674.Recovery.degree l+1 : Nat) : ℝ))

theorem MarkedFamily.witnessed {l : Fin 3} {x : Position l → Word} (h : MarkedFamily x) :
    Witnessed l x := by
  obtain ⟨D,raw,inj,sub,size,overlap,shared⟩ := h.shared
  unfold Witnessed
  refine witness_of_marks (ε := allowance l) embed x D inj raw sub size ?_
    (fun _ e => shared e) (power l) (initialWidth l) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j h
    refine le_trans (card_le_card ?_) (overlap i j h)
    intro b hb
    simp only [mem_inter] at hb ⊢
    exact hb
  · fin_cases l <;> decide
  · fin_cases l <;> decide
  · fin_cases l <;> decide

  · fin_cases l <;> norm_num [power, Packed674.Recovery.degree, allowance]
  · rw [show Fintype.card (Position l) = domainSize l from Fintype.card_fin _]
    fin_cases l <;> decide +kernel
  · rw [show Fintype.card (Label l) = 2^listBits l+1 from Fintype.card_fin _]
    fin_cases l <;> decide +kernel
/-- Different bands may use different trials. The cover is checked on a
single scalar, the smallest selected frequency, or one for an empty prefix. -/
structure Cover (n q d m N : Nat) (ε : ℝ) where
  count : Nat
  small : count ≤ 32
  mix : Fin count → Mixture
  valid : ∀ i, (mix i).Valid n q d m N ε
  covers : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∃ i, (mix i).lo ≤ y ∧ y ≤ (mix i).hi

/-- The finite certificate only needs adjacent endpoints, the first lower
endpoint and the last upper endpoint to certify coverage. -/
def Cover.from_chain {n q d m N k : Nat} {ε : ℝ} (mix : Fin (k+1) → Mixture)
    (small : k+1 ≤ 32) (ok : ∀ i, (mix i).Valid n q d m N ε)
    (first : (mix 0).lo ≤ 0) (last : 1 ≤ (mix (Fin.last k)).hi)
    (edges : ∀ i : Fin k, (mix i.succ).lo ≤ (mix i.castSucc).hi) :
    Cover n q d m N ε := by
  refine ⟨k+1,small,mix,ok,?_⟩
  intro y lo hi
  let S := univ.filter fun i => y ≤ (mix i).hi
  have ne : S.Nonempty := ⟨Fin.last k,mem_filter.mpr ⟨mem_univ _,hi.trans last⟩⟩
  obtain ⟨i,mem,least⟩ := S.exists_min_image Fin.val ne
  refine ⟨i,?_,(mem_filter.mp mem).2⟩
  cases i using Fin.cases with
  | zero => exact first.trans lo
  | succ j =>
    by_contra! h
    have prev : j.castSucc ∈ S := mem_filter.mpr ⟨mem_univ _,h.le.trans (edges j)⟩
    exact (Nat.not_succ_le_self j.val) (least _ prev)

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N : Nat} {ε : ℝ}

theorem cutoff (P : Finset J) (p : J → ℝ)
    (rangeP : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (sorted : ∀ i ∈ P, ∀ j ∉ P, p j ≤ p i) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ∀ j, (j ∈ P → y ≤ p j) ∧ (j ∉ P → p j ≤ y) := by
  rcases P.eq_empty_or_nonempty with h|h
  · subst P
    exact ⟨1,zero_le_one,le_rfl,fun j => ⟨(fun hj => by simp at hj),fun _ => (rangeP j).2⟩⟩
  obtain ⟨i,hi,least⟩ := P.exists_min_image p h
  exact ⟨p i,(rangeP i).1,(rangeP i).2,fun j => ⟨least j,sorted i hi j⟩⟩

theorem count_witnesses [instJ : DecidableEq J] (v : I ↪ F)
    (C : Cover (Fintype.card J) (Fintype.card I) d m N ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, Witness v x P p d m N ε) :
    bad.card * 2^256 ≤ Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p good using wit
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  refine band_union bad univ (by rw [card_univ,Fintype.card_fin]; exact C.small) event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)

abbrev LayerCover (l : Fin 3) :=
  Cover (domainSize l) (2^64) (Packed674.Recovery.degree l) (agreement l) (retained l)
    (allowance l * ((Packed674.Recovery.degree l+1 : Nat) : ℝ))
/-- Layer targets coincide definitionally with the marked-family bound. -/
def frozenLayer (l : Fin 3) : Layer :=
  ⟨domainSize l,Packed674.Recovery.degree l,agreement l,retained l,
    if l = 0 then 50 else if l = 1 then 83 else 114⟩

/-- Supply the small adjacency proof separately from the independently
checked band certificates. No arithmetic check is repeated in this step. -/
def layerCover (l : Fin 3) (bands : List RawBand) (adj : bandsOK bands = true)
    (checks : bands.all (fun b => b.check (frozenLayer l)) = true) : LayerCover l := by
  rw [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at adj
  rw [List.all_eq_true] at checks
  refine ⟨bands.length,adj.1,fun i => (bands.get i).mix,?_,?_⟩
  · intro i
    exact RawBand.valid (bands.get i) (frozenLayer l) (checks _ (List.get_mem bands i))
  · intro y low high
    obtain ⟨b,mem,hit⟩ := bandsChain_covers adj.2 (by simpa using low) high
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by rw [hi]; exact hit⟩

/-- Assemble the three independent layer results. -/
def allLayerCovers (first : LayerCover 0) (second : LayerCover 1) (third : LayerCover 2) :
    ∀ l, LayerCover l
  | ⟨0,_⟩ => first
  | ⟨1,_⟩ => second
  | ⟨2,_⟩ => third

def packedCovers : ∀ l, LayerCover l :=
  allLayerCovers (layerCover 0 rows0 covered0 checked0)
    (layerCover 1 rows1 covered1 checked1) (layerCover 2 rows2 covered2 checked2)

theorem marked [Fintype Word] (hw : Fintype.card Word = 2^64) (l : Fin 3) :
    (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
      Fintype.card (Position l → Word) := by
  let C := packedCovers
  suffices bound : (univ.filter (Witnessed l)).card * 2^256 ≤
      Fintype.card (Position l → Word) by
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) bound
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.witnessed⟩
  have c : Cover (Fintype.card (Position l)) (Fintype.card Word) (Packed674.Recovery.degree l)
      (agreement l) (retained l) (allowance l * ((Packed674.Recovery.degree l+1 : Nat) : ℝ)) := by
    rw [hw,show Fintype.card (Position l) = domainSize l from Fintype.card_fin _]
    exact C l
  refine count_witnesses (I := Word) (J := Position l) embed c (univ.filter (Witnessed l)) ?_
  intro x hx
  exact (mem_filter.mp hx).2

def wordEquiv : Word ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
local instance : Fintype Word := Fintype.ofEquiv _ wordEquiv.symm

theorem marked64 (l : Fin 3) :
    (univ.filter (fun x : Position l → Word => MarkedFamily x)).card * 2^256 ≤
      Fintype.card (Position l → Word) :=
  marked ((Fintype.card_congr wordEquiv).trans (Fintype.card_fin _)) l

end
end Lvm6.Balanced.Adaptive.DensePruning

end ScopePackedMarked

section ScopePackedRetain


namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def seekInit : XIR := .seq (.blk [.const 200 (toWord coords),.const 201 0,
    .const 203 (toWord countAddr)]) (.load 199 203)
def seekBody : XIR := .seq (.load 202 200) (.blk [
    .op .eq 202 202 187,.op .or 201 201 202,.op .add 200 200 cOne])
def seek (l : Fin 3) : XIR :=
  .seq seekInit (.loopK 198 199 (toWord (quota l)) seekBody)

theorem seek_static (l : Fin 3) : WF (seek l) ∧ NoLoopT (seek l) ∧ hasOut (seek l) = false ∧
    LoK (seek l) ∧ sizeIR (seek l) = 26 ∧ ∀ t, cost (seek l) t = 16+10*quota l := by
  have h : quota l < 2^64 := by have := quota_bound l; omega
  simp +decide [seek,seekInit,seekBody,WF,Writes,NoLoopT,hasOut,LoK,
    sizeIR,cost,blkSteps,toNat_toWord h]
  omega

theorem seek_count (M : Mem) (hs : Inv M) {n k : Nat} (hn : rd M 199 = toWord n)
    (hk : n ≤ k) (hb : k < 2^64) :
    (rd (entryK 198 199 (toWord k) M) 198).toNat = n := by
  have hm := hs.1
  unfold regs at hm
  rcases hk.eq_or_lt with rfl|hlt
  · rw [entryK_count hs (by decide) (by decide) (by decide) hn,toNat_toWord hb]
  unfold entryK
  dsimp only
  rw [rd_set_ne (by decide : 198 ≠ 199),hn,rd_set_self (j := 198) (by omega)]
  have he : XOp.ltu.eval (toWord n) (toWord k) = 1 := by
    simp [XOp.eval,BitVec.lt_def,toNat_toWord (hlt.trans hb),toNat_toWord hb,hlt]
  rw [he,rd_set_self (by simp [cTmp]; omega),ite_eq_right (by decide),
    rd_set_self (by simp; omega),rd_set_ne (by decide : cTmp ≠ 199),
    rd_set_ne (by decide : 198 ≠ 199),hn]
  simp [XOp.eval,toNat_toWord (hlt.trans hb)]

def Seen (M : Mem) (x : Word) (n : Nat) : Prop := ∃ i < n, rd M (coords+i) = x

theorem seen_succ (M : Mem) (x : Word) (n : Nat) :
    Seen M x (n+1) ↔ Seen M x n ∨ rd M (coords+n) = x := by
  unfold Seen
  exact Nat.exists_lt_succ_right

theorem seek_step (I : Array Word) (s : St) (hs : Inv s.M) {j : Nat} (hj : j ≤ 65554)
    (hp : rd s.M 200 = toWord (coords+j)) :
    let v := decS 198 (semXIR I seekBody s)
    Inv v.M ∧ rd v.M 200 = toWord (coords+(j+1)) ∧
    rd v.M 201 = (rd s.M 201 ||| (if rd s.M (coords+j) = rd s.M 187 then 1 else 0)) ∧
    ∀ i, i ≠ 198 → i ≠ 200 → i ≠ 201 → i ≠ 202 → rd v.M i = rd s.M i := by
  have hw : WF seekBody := by simp [seekBody,WF,Prim.dst]
  let u := semXIR I (.load 202 200) s
  obtain ⟨hl,hf,hu⟩ := load_sem I s hs (d := 202) (by decide) (by decide) hp
    (by unfold coords countAddr; omega)
  change rd u.M 202 = _ at hl
  change ∀ i, i ≠ 202 → rd u.M i = rd s.M i at hf
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_decS (inv_sem I hw hs) (by decide),?_,?_,?_⟩
  · rw [rd_decS (by decide),seekBody,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd,hf 200 (by decide),hf cOne (by decide),hp,hone,show cOne ≠ 201 by decide,show cOne ≠ 202 by decide,add_toWord,Nat.add_assoc]
  · rw [rd_decS (by decide),seekBody,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I u hu.1]
    simp [kcEval,kcStep,upd,XOp.eval,hl,hf 187 (by decide),hf 201 (by decide)]
  · intro i hi h1 h2 h3
    rw [rd_decS (Ne.symm hi)]
    by_cases hr : i < regs
    · exact frame I _ s hw hs i hr (by simp [seekBody,Writes,Prim.dst]; omega)
    · exact hframe I _ s (by simp [seekBody,Lo,Prim.dst,regs]) i (by omega)

def SeekInv (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 200 = toWord (coords+j) ∧ rd v.M 187 = rd M 187 ∧
  (∀ i, rd v.M (coords+i) = rd M (coords+i)) ∧
  (rd v.M 201 = 0 ↔ ¬ Seen M (rd M 187) j)

theorem seek_next (I : Array Word) (M : Mem) (j : Nat) (s : St) (hj : j ≤ 65554)
    (h : SeekInv M j s) : SeekInv M (j+1) (decS 198 (semXIR I seekBody s)) := by
  obtain ⟨hs,hp,hx,hf,hb⟩ := h
  obtain ⟨hi,ha,ho,hk⟩ := seek_step I s hs hj hp
  refine ⟨hi,ha,(hk 187 (by decide) (by decide) (by decide) (by decide)).trans hx,?_,?_⟩
  · intro i
    unfold coords countAddr
    exact (hk _ (by omega) (by omega) (by omega) (by omega)).trans (hf i)
  · rw [ho,hf,hx,seen_succ]
    by_cases he : rd M (coords+j) = rd M 187
    · simp [he]
    · simpa [he] using hb

theorem seek_start (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3) :
    let u := semXIR I seekInit s
    Inv u.M ∧ rd u.M 199 = rd s.M countAddr ∧
      SeekInv s.M 0 ⟨entryK 198 199 (toWord (quota l)) u.M,u.o⟩ := by
  let p : List Prim := [.const 200 (toWord coords),.const 201 0,.const 203 (toWord countAddr)]
  let v := semXIR I (.blk p) s
  have hv : Inv v.M := inv_sem I (by simp [p,WF,Prim.dst]) hs
  have hr : rd v.M = kcEval p (rd s.M) := kc_blk_rd (by simp [p,Prim.dst]) I s hs.1
  have ha : rd v.M 203 = toWord countAddr := by rw [hr]; simp [p,kcEval,kcStep,upd]
  obtain ⟨hn,hf,hu⟩ := load_sem I v hv (d := 199) (by decide) (by decide) ha (by decide)
  dsimp only [seekInit,semXIR_seq,SeekInv]
  refine ⟨hu,hn.trans ?_,inv_entryK hu (by decide),?_,?_,?_,?_⟩
  · rw [hr]; simp [p,kcEval,kcStep,upd,countAddr]
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd]
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd]
  · intro i
    have h : regs ≤ coords+i := by unfold coords countAddr regs; omega
    have hb : 256 ≤ coords+i := h
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega),hf _ (by omega)]
    exact hframe I (.blk p) s (by simp [p,Lo,Prim.dst,regs]) _ h
  · rw [entryK_frame _ (by decide) (by decide),hf _ (by decide),hr]
    simp [p,kcEval,kcStep,upd,Seen]

theorem seek_sem (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 3)
    {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (seek l) s
    SeekInv s.M n v ∧ rd v.M 199 = toWord n ∧
    (∀ i, regs ≤ i → rd v.M i = rd s.M i) ∧
    (∀ i < 198, i ≠ cTmp → rd v.M i = rd s.M i) ∧ rd v.M 209 = rd s.M 209 := by
  obtain ⟨hw,_,_,hl,_⟩ := seek_static l
  obtain ⟨hu,he,h0⟩ := seek_start I s hs l
  have hb := quota_bound l
  let u := semXIR I seekInit s
  have hc' : rd u.M 199 = toWord n := he.trans hc
  refine ⟨?_,?_,hframeK I _ s hl,?_,?_⟩
  · rw [seek,semXIR_seq,semXIR,seek_count _ hu hc' hn (by omega)]
    have step' : ∀ j v, j < n → SeekInv s.M j v →
        SeekInv s.M (j+1) (decS 198 (semXIR I seekBody v)) :=
      fun j v hj hh => seek_next I _ j v (by omega) hh
    simpa only [Nat.zero_add] using iterL_ind (SeekInv s.M) step' n 0 _ (by omega) h0
  · rw [seek,semXIR_seq]
    exact (frame I _ u hw.2 hu 199 (by decide)
      (by simp [seekBody,Writes,Prim.dst,cTmp])).trans hc'
  · intro i hi ht
    exact frame I _ s hw hs i (by unfold regs; omega) (by
      simp [seek,seekInit,seekBody,Writes,Prim.dst,ht]; omega)
  · exact frame I _ s hw hs 209 (by decide) (by simp [seek,seekInit,seekBody,Writes,Prim.dst,cTmp])
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def savePrep : List Prim :=
  [.const 204 (toWord countAddr),.const 205 (toWord positions),
   .op .add 205 205 199,.op .add 206 199 cOne]
def save : XIR := .seq (.blk savePrep)
  (.seq (.store 200 187) (.seq (.store 205 crP) (.store 204 206)))
def room (l : Fin 3) : XIR := .blk [.const 207 (toWord (quota l)),.op .ltu 207 199 207]
def retain (l : Fin 3) : XIR := .seq (seek l) (.seq (room l)
  (.ite 201 (.blk []) (.ite 207 save (.blk []))))

theorem retain_static (l : Fin 3) : WF (retain l) ∧ NoLoopT (retain l) ∧
    hasOut (retain l) = false ∧ ¬ Writes (retain l) 196 ∧ ¬ Writes (retain l) crP ∧
    sizeIR (retain l) = 60 ∧ ∀ t, cost (retain l) t = 45 + 10*quota l := by
  obtain ⟨hw,hn,ho,_,hs,hc⟩ := seek_static l
  have hh : ¬ Writes (seek l) 196 ∧ ¬ Writes (seek l) crP := by
    simp +decide [seek,seekInit,seekBody,Writes,crP]
  simp +decide [retain,save,savePrep,room,WF,NoLoopT,hasOut,Writes,Prim.dst,hw,hn,ho,hh.1,hh.2,
    sizeIR,cost,blkSteps,hs,hc]
  omega

/-- Only three cells may change. The old payload is left in the log
and can be read again at the retained position. -/
def Saved (M : Mem) (n : Nat) (i : Nat) : Word :=
  if i = countAddr then toWord (n+1)
  else if i = positions+n then rd M crP
  else if i = coords+n then rd M 187
  else rd M i

theorem save_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {n : Nat} (hn : n < 65554) (hc : rd s.M 199 = toWord n) (ha : rd s.M 200 = toWord (coords+n)) :
    ∀ i, regs ≤ i → rd (semXIR I save s).M i = Saved s.M n i := by
  let u := semXIR I (.blk savePrep) s
  let v := semXIR I (.store 200 187) u
  let w := semXIR I (.store 205 crP) v
  have hu : Inv u.M := inv_sem I (by simp [savePrep,WF,Prim.dst]) hs
  have hr : rd u.M = kcEval savePrep (rd s.M) := kc_blk_rd (by simp [savePrep,Prim.dst]) I s hs.1
  have h1 : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have hp : rd u.M 200 = toWord (coords+n) := by rw [hr]; simp [savePrep,kcEval,kcStep,upd,ha]
  have hpos : rd u.M 205 = toWord (positions+n) := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,hc,add_toWord]
  have hcnt : rd u.M 204 = toWord countAddr := by rw [hr]; simp [savePrep,kcEval,kcStep,upd]
  have hnext : rd u.M 206 = toWord (n+1) := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,hc,h1,show cOne ≠ 204 by decide,
      show cOne ≠ 205 by decide,add_toWord]
  have he : rd u.M 187 = rd s.M 187 ∧ rd u.M crP = rd s.M crP := by
    rw [hr]; simp [savePrep,kcEval,kcStep,upd,crP]
  have hzu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have hzv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hzu
  have hzw : XB.mem6B ≤ w.M.size := by unfold w; rw [size_sem]; exact hzv
  have hb : 256 ≤ coords+n ∧ coords+n < positions+n ∧ positions+n < XB.mem6B := by
    unfold positions coords countAddr XB.mem6B; omega
  unfold XB.mem6B at hb hzu hzv hzw
  obtain ⟨hx,hf,hv⟩ := store_sem I u hu (v := 187) (by decide) (by decide) hp
    (by unfold regs; omega) (by omega) (by omega)
  have hpos' : rd v.M 205 = toWord (positions+n) := (hf 205 (by omega) (by decide)).trans hpos
  obtain ⟨hy,hg,hw⟩ := store_sem I v hv (v := crP) (by decide) (by decide) hpos'
    (by unfold regs; omega) (by omega) (by omega)
  have hcnt' : rd w.M 204 = toWord countAddr := (hg 204 (by omega) (by decide)).trans
    ((hf 204 (by omega) (by decide)).trans hcnt)
  obtain ⟨hz',hk,_⟩ := store_sem I w hw (v := 206) (by decide) (by decide) hcnt'
    (by decide) (by decide) (by unfold countAddr; omega)
  intro i hi
  unfold regs at hi
  rw [save,semXIR_seq,semXIR_seq,semXIR_seq,Saved]
  split
  next h =>
    subst i
    exact hz'.trans ((hg 206 (by omega) (by decide)).trans ((hf 206 (by omega) (by decide)).trans hnext))
  next h =>
    rw [hk i h (by unfold cTmp; omega)]
    split
    next e =>
      subst i
      exact hy.trans ((hf crP (by unfold crP; omega) (by decide)).trans he.2)
    next e =>
      rw [hg i e (by unfold cTmp; omega)]
      split
      next a => subst i; exact hx.trans he.1
      next a =>
        exact (hf i a (by unfold cTmp; omega)).trans
          (hframe I (.blk savePrep) s (by simp [savePrep,Lo,Prim.dst,regs]) i hi)

theorem room_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {n : Nat} (hc : rd s.M 199 = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (room l) s
    (rd v.M 207 = 0 ↔ ¬ n < quota l) ∧ ∀ i, i ≠ 207 → rd v.M i = rd s.M i := by
  have hb : quota l < 2^64 := by have := quota_bound l; omega
  dsimp only
  rw [room,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hc,BitVec.lt_def,toNat_toWord (hn.trans_lt hb),toNat_toWord hb]
  · intro i hi; simp [kcEval,kcStep,upd,hi]

theorem empty_block (I : Array Word) (s : St) : semXIR I (.blk []) s = s := rfl

open scoped Classical in
theorem retain_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    let v := semXIR I (retain l) s
    rd v.M 209 = rd s.M 209 ∧
    ∀ i, regs ≤ i → rd v.M i =
      if n < quota l ∧ ¬ Seen s.M (rd s.M 187) n then Saved s.M n i else rd s.M i := by
  let u := semXIR I (seek l) s
  let w := semXIR I (room l) u
  obtain ⟨⟨hu,ha,hx,_,hb⟩,hcount,hf,hk,_⟩ := seek_sem I s hs l hc hn
  have hw : Inv w.M := inv_sem I (by simp [room,WF,Prim.dst]) hu
  obtain ⟨he,hg⟩ := room_sem l I u hu hcount hn
  change rd w.M 207 = 0 ↔ ¬ n < quota l at he
  have hp : rd w.M crP = rd s.M crP :=
    (hg crP (by decide)).trans (hk crP (by decide) (by decide))
  have hx' : rd w.M 187 = rd s.M 187 := (hg 187 (by decide)).trans hx
  have hb' : rd w.M 201 = 0 ↔ ¬ Seen s.M (rd s.M 187) n := by
    rw [hg 201 (by decide)]; exact hb
  have hz' : XB.mem6B ≤ w.M.size := by unfold w u; rw [size_sem,size_sem]; exact hz
  have h209 : ¬ Writes (retain l) 209 := by
    simp +decide [retain,seek,seekInit,seekBody,room,save,savePrep,Writes,Prim.dst]
  refine ⟨frame I _ s (retain_static l).1 hs 209 (by decide) h209,?_⟩
  intro i hi
  have hwi : rd w.M i = rd s.M i := (hg i (by unfold regs at hi; omega)).trans (hf i hi)
  rw [retain,semXIR_seq,semXIR_seq]
  change rd (semXIR I (.ite 201 (.blk []) (.ite 207 save (.blk []))) w).M i = _
  rw [semXIR]
  by_cases h : ¬ Seen s.M (rd s.M 187) n
  · rw [ite_eq_left (hb'.mpr h),semXIR]
    by_cases hlt : n < quota l
    · rw [ite_eq_right (mt he.mp (not_not.mpr hlt)),ite_eq_left ⟨hlt,h⟩]
      rw [save_sem I w hw hz' (hlt.trans_le (quota_bound l))
        ((hg 199 (by decide)).trans hcount) ((hg 200 (by decide)).trans ha) i hi]
      simp only [Saved,hwi,hp,hx']
    · rw [ite_eq_left (he.mpr hlt),ite_eq_right (fun k => hlt k.1)]
      rw [empty_block,hwi]
  · rw [ite_eq_right (mt hb'.mp h),ite_eq_right (fun k => h k.2)]
    rw [empty_block,hwi]
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Select
set_option autoImplicit false
variable {n : Nat} {S : Type} [DecidableEq S] (w : Fin n → S)

theorem scan_append (xs ys acc : List (Fin n)) :
    scan w acc (xs ++ ys) = scan w (scan w acc xs) ys := by
  induction xs generalizing acc with
  | nil => simp [scan]
  | cons i xs ih => simp only [List.cons_append,scan,ih]

theorem pick_append (ok : Fin n → Bool) (xs : List (Fin n)) (k : Nat) (i : Fin n) :
    let a := pick w ok xs k
    pick w ok (xs ++ [i]) k =
      if ok i = true ∧ a.length < k ∧ w i ∉ a.map w then a ++ [i] else a := by
  let ys := scan w [] (xs.filter ok)
  by_cases ho : ok i = true
  · simp only [pick,List.filter_append,List.filter_cons,ho,ite_true,List.filter_nil,
      scan_append,scan,← show ys = scan w [] (xs.filter ok) from rfl,true_and]
    by_cases h : ys.length < k
    · have ha : ys.reverse.length ≤ k := by simpa using h.le
      rw [List.take_of_length_le ha]
      simp only [List.length_reverse,h,true_and,List.map_reverse,List.mem_reverse]
      split
      next hm => simp [List.take_of_length_le ha]
      next hm =>
        rw [List.reverse_cons,List.take_of_length_le (by simp; omega)]
    · have he : (ys.reverse.take k).length = k := by simp [Nat.min_eq_left (le_of_not_gt h)]
      simp only [he,lt_self_iff_false,false_and,ite_false]
      split
      · rfl
      · rw [List.reverse_cons,List.take_append_of_le_length (by simp; omega)]
  · simp [pick,ho]
end Lvm6.Balanced.Select

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {n : Nat} (x : Fin n → Word)

def Stores (M : Mem) (xs : List (Fin n)) : Prop :=
  rd M countAddr = toWord xs.length ∧
  ∀ j (hj : j < xs.length), rd M (coords+j) = x xs[j] ∧
    rd M (positions+j) = toWord xs[j].val

theorem stored_seen {M : Mem} {xs : List (Fin n)} (h : Stores x M xs) (a : Word) :
    Seen M a xs.length ↔ a ∈ xs.map x := by
  constructor
  · rintro ⟨j,hj,e⟩
    exact List.mem_map.mpr ⟨xs[j],List.getElem_mem hj,(h.2 j hj).1.symm.trans e⟩
  · intro hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    exact ⟨j,hj,(h.2 j hj).1⟩

theorem stores_frame {M N : Mem} {xs : List (Fin n)} (h : Stores x M xs)
    (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Stores x N xs := by
  refine ⟨(hf _ (by decide)).trans h.1,fun j hj => ?_⟩
  rw [hf _ (by unfold coords countAddr regs; omega),hf _ (by unfold positions coords countAddr regs; omega)]
  exact h.2 j hj

theorem stores_append {M N : Mem} {xs : List (Fin n)} (h : Stores x M xs)
    (hb : xs.length < 65554) (i : Fin n) (hx : rd M 187 = x i) (hp : rd M crP = toWord i.val)
    (hf : ∀ j, regs ≤ j → rd N j = Saved M xs.length j) : Stores x N (xs ++ [i]) := by
  have ha : regs ≤ countAddr ∧ countAddr < coords ∧ positions = coords+65554 := by decide
  refine ⟨?_,fun j hj => ?_⟩
  · rw [hf _ ha.1]; simp [Saved]
  rw [hf _ (by omega),hf _ (by omega)]
  by_cases hj' : j < xs.length
  · rw [List.getElem_append_left hj',Saved,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),Saved,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.2 _ hj'
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have e : j = xs.length := by omega
    subst j
    rw [List.getElem_append_right (by omega)]
    simp [Saved,show coords+xs.length ≠ countAddr by omega,
      show positions+xs.length ≠ countAddr by omega,show coords ≠ positions by omega,hx,hp]

theorem retain_stores (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {xs : List (Fin n)} (h : Stores x s.M xs)
    (hn : xs.length ≤ quota l) (i : Fin n) (hx : rd s.M 187 = x i) (hp : rd s.M crP = toWord i.val) :
    Stores x (semXIR I (retain l) s).M
      (if xs.length < quota l ∧ x i ∉ xs.map x then xs ++ [i] else xs) := by
  obtain ⟨_,hf⟩ := retain_sem l I s hs hz h.1 hn
  simp only [hx,stored_seen x h] at hf
  split
  next he =>
    exact stores_append x h (he.1.trans_le (quota_bound l)) i hx hp
      (fun j hj => (hf j hj).trans (ite_eq_left he))
  next he => exact stores_frame x h (fun j hj => (hf j hj).trans (ite_eq_right he))
end Lvm6.Balanced.Rows
namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Only the counter needs clearing. The membership test stops at that count. -/
def resetRows : XIR := .seq (.blk [.const 204 (toWord countAddr),.const 205 0]) (.store 204 205)
def acceptRow (l : Fin 3) (test : XIR) : XIR := .seq test (.ite 208 (retain l) (.blk []))
theorem accept_static (l : Fin 3) {test : XIR} (h : SafeTest test) :
    SafeTest (acceptRow l test) ∧ sizeIR (acceptRow l test) = sizeIR test+63 ∧
    ∀ t, cost (acceptRow l test) t = cost test t + 47 + 10*quota l := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  obtain ⟨aw,an,ao,ac,ap,az,at'⟩ := retain_static l
  simp [acceptRow,SafeTest,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,hw,hn,ho,hc,hp,
    aw,an,ao,ac,ap,az,at']
  intro t; omega

def Outside (M N : Mem) : Prop :=
  N.size = M.size ∧ rd N 209 = rd M 209 ∧
  ∀ i, regs ≤ i → (i < countAddr ∨ positions+65554 ≤ i) → rd N i = rd M i

theorem Outside.trans {A B C : Mem} (a : Outside A B) (b : Outside B C) : Outside A C :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun i hi ho => (b.2.2 i hi ho).trans (a.2.2 i hi ho)⟩

theorem reset_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I resetRows s
    Inv v.M ∧ Outside s.M v.M ∧ rd v.M countAddr = toWord 0 := by
  let p : List Prim := [.const 204 (toWord countAddr),.const 205 0]
  let u := semXIR I (.blk p) s
  have hu : Inv u.M := inv_sem I (by simp [WF,p,Prim.dst]) hs
  have hr : rd u.M = kcEval p (rd s.M) := kc_blk_rd (by simp [p,Prim.dst]) I s hs.1
  have hp : rd u.M 204 = toWord countAddr := by rw [hr]; simp [p,kcEval,kcStep,upd]
  have hv : rd u.M 205 = toWord 0 := by rw [hr]; simp [p,kcEval,kcStep,upd,toWord_zero']
  obtain ⟨he,hf,hi⟩ := store_sem I u hu (v := 205) (by decide) (by decide) hp
    (by decide) (by decide) (by unfold u; rw [size_sem]; exact lt_of_lt_of_le (by decide) hz)
  refine ⟨hi,⟨size_sem I resetRows s,?_,?_⟩,he.trans hv⟩
  · exact frame I resetRows s (by simp [resetRows,WF,Prim.dst,cTmp]) hs 209 (by decide)
      (by simp [resetRows,Writes,Prim.dst,cTmp])
  · intro i hir ho
    have := show countAddr < positions+65554 by decide
    exact (hf i (by omega) (by unfold regs at hir; unfold cTmp; omega)).trans
      (hframe I (.blk p) s (by simp [p,Lo,Prim.dst,regs]) i hir)

theorem retain_outside (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota l) :
    Outside s.M (semXIR I (retain l) s).M := by
  obtain ⟨hp,hf⟩ := retain_sem l I s hs hz hc hn
  refine ⟨size_sem I _ _,hp,fun i hi ho => ?_⟩
  rw [hf i hi]
  split
  next h =>
    have := quota_bound l
    have hb : countAddr < coords ∧ positions = coords+65554 := by decide
    rw [Saved,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  next => rfl

open Adaptive.DensePruning
variable {l : Fin 3} (x : Fin (domainSize l) → Word) (ok : Fin (domainSize l) → Bool)
def chosen (j : Nat) := Select.pick x ok ((List.finRange _).take j) (quota l)

theorem chosen_bound (j : Nat) : (chosen x ok j).length ≤ quota l := by
  simp [chosen,Select.pick]

theorem chosen_next (j : Nat) (hj : j < domainSize l) :
    let i : Fin (domainSize l) := ⟨j,hj⟩
    let a := chosen x ok j
    chosen x ok (j+1) =
      if ok i = true ∧ a.length < quota l ∧ x i ∉ a.map x then a ++ [i] else a := by
  unfold chosen
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.getElem_finRange]
  exact Select.pick_append x ok _ _ _
end Lvm6.Balanced.Rows

end ScopePackedRetain

section ScopePackedCollect

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

open Adaptive.DensePruning
def cursor : Nat := 195
def beginScan (l : Fin 3) : XIR := .blk [.const cursor 0,.const 197 (toWord (domainSize l))]
def advance : XIR := .blk [.op .add cursor cursor cOne]
def step (l : Fin 3) (takeRow : XIR) : XIR := .seq takeRow advance
def scanRows (l : Fin 3) (takeRow : XIR) : XIR :=
  .seq (beginScan l) (.loopK 196 197 (toWord (domainSize l)) (step l takeRow))

theorem count_lt (l : Fin 3) : domainSize l < 2^64 := by fin_cases l <;> decide
theorem advance_sem (I : Array Word) (s : St) (hs : Inv s.M) {j : Nat}
    (hj : rd s.M cursor = toWord j) :
    let v := decS 196 (semXIR I advance s)
    Inv v.M ∧ rd v.M cursor = toWord (j+1) ∧
    ∀ k, k < regs → k ≠ 196 → k ≠ cursor → rd v.M k = rd s.M k := by
  have hw : WF advance := by simp [advance,WF,Prim.dst,cursor]
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_decS (inv_sem I hw hs) (by decide),?_,?_⟩
  · rw [rd_decS (by decide),advance,kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,XOp.eval,hj,hone,toWord_add]
  · intro k hr he hk
    rw [rd_decS (Ne.symm he)]
    exact frame I _ s hw hs k hr (by simp [advance,Writes,Prim.dst,Ne.symm hk])

/-- The scan reserves the log offset and the heap for state carried
between iterations. The consumer may update the heap. -/
def Stable (P : Nat → Mem → Prop) : Prop :=
  ∀ j M N, P j M → N.size = M.size → rd N 209 = rd M 209 →
    (∀ k, regs ≤ k → rd N k = rd M k) → P j N


theorem scan_run (I : Array Word) (l : Fin 3)
    (a : XIR) (ha : WF a) (hc : ¬ Writes a cursor)
    (P : Nat → Mem → Prop) (stable : Stable P)
    (consume : ∀ j (v : St), j < domainSize l → Inv v.M → P j v.M → rd v.M cursor = toWord j →
      P (j+1) (semXIR I a v).M)
    (s : St) (hs : Inv s.M) (h0 : P 0 s.M) :
    let v := semXIR I (scanRows l a) s
    Inv v.M ∧ P (domainSize l) v.M ∧ rd v.M cursor = toWord (domainSize l) := by
  let u := semXIR I (beginScan l) s
  have hw : WF (beginScan l) := by simp [beginScan,WF,Prim.dst,cursor]
  have hu : Inv u.M := inv_sem I hw hs
  have hu' : rd u.M 197 = toWord (domainSize l) ∧ rd u.M cursor = toWord 0 := by
    unfold u beginScan
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord_zero']
  let Q : Nat → St → Prop := fun j v => Inv v.M ∧ P j v.M ∧ rd v.M cursor = toWord j
  change Q (domainSize l) (semXIR I (scanRows l a) s)
  rw [scanRows,semXIR_seq]
  refine loopK_run I (c := 196) (n := 197) (step l a) Q u hu (by decide)
    (by decide) (by decide) hu'.1 (count_lt l) ?_ ?_
  · dsimp only [Q]
    refine ⟨inv_entryK hu (by decide),stable 0 s.M (entryK 196 197 (toWord (domainSize l)) u.M) h0 (by simp [u]) ?_ ?_,?_⟩
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (domainSize l)) u.M (by decide) (by decide)).trans
        (frame I _ s hw hs 209 (by decide) (by simp [beginScan,Writes,Prim.dst,cursor]))
    · intro k hk
      unfold regs at hk
      exact (entryK_frame (c := 196) (n := 197) (K := toWord (domainSize l)) u.M (by omega) (by unfold cTmp; omega)).trans
        (hframe I (beginScan l) s (by simp [beginScan,Lo,Prim.dst,cursor,regs]) k hk)
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (domainSize l)) u.M (by decide) (by decide)).trans hu'.2
  · intro j w hj hq
    dsimp only [Q] at hq ⊢
    obtain ⟨hi,hp,hpos⟩ := hq

    rw [step,semXIR_seq]
    have hnext := consume j w hj hi hp hpos
    let z := semXIR I a w
    have hz : Inv z.M := inv_sem I ha hi
    have hzj : rd z.M cursor = toWord j := (frame I _ w ha hi cursor (by decide) hc).trans hpos
    obtain ⟨hi',hj'',hk⟩ := advance_sem I z hz hzj
    change Inv (decS 196 (semXIR I advance z)).M ∧ P (j+1) (decS 196 (semXIR I advance z)).M ∧ rd (decS 196 (semXIR I advance z)).M cursor = toWord (j+1)
    refine ⟨hi',stable (j+1) z.M (decS 196 (semXIR I advance z)).M hnext (by simp) (hk 209 (by decide) (by decide) (by decide)) ?_,hj''⟩
    intro k hkr
    unfold regs at hkr
    exact (rd_decS (c := 196) (i := k) (by omega) (semXIR I advance z)).trans (hframe I advance z (by simp [advance,Lo,Prim.dst,cursor,regs]) k hkr)
end Lvm6.Balanced.Rows

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def SafeProbe (a : XIR) := WF a ∧ NoLoopT a ∧ hasOut a = false ∧
  ¬ Writes a 196 ∧ ¬ Writes a cursor

def collect (l : Fin 3) (test : XIR) : XIR := .seq resetRows (scanRows l (acceptRow l test))

theorem accept_safe (l : Fin 3) {test : XIR} (h : SafeProbe test) :
    SafeProbe (acceptRow l test) ∧ sizeIR (acceptRow l test) = sizeIR test+63 ∧
    ∀ t, cost (acceptRow l test) t = cost test t + 47 + 10*quota l := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  obtain ⟨aw,an,ao,ac,_,az,at'⟩ := retain_static l
  have ap : ¬ Writes (retain l) cursor := by
    simp +decide [retain,seek,seekInit,seekBody,room,save,savePrep,Writes,Prim.dst,cursor]
  simp [acceptRow,SafeProbe,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,hw,hn,ho,hc,hp,
    aw,an,ao,ac,ap,az,at']
  intro t; omega

variable {l : Fin 3} (x : Fin (domainSize l) → Word) (ok : Fin (domainSize l) → Bool)
def ProbeOk (I : Array Word) (M : Mem) (test : XIR) : Prop :=
  ∀ (i : Fin (domainSize l)) (v : St), Inv v.M → Outside M v.M → rd v.M cursor = toWord i.val →
    let u := semXIR I test v
    rd u.M 209 = rd v.M 209 ∧ (∀ k, regs ≤ k → rd u.M k = rd v.M k) ∧
    (rd u.M 208 ≠ 0 ↔ ok i = true) ∧ (ok i = true → rd u.M 187 = x i) ∧ rd u.M crP = toWord i.val

def Collected (M : Mem) (j : Nat) (N : Mem) : Prop := Outside M N ∧ Stores x N (chosen x ok j)

theorem collected_stable (M : Mem) : Stable (Collected x ok M) := by
  intro j A B h he hp hf
  exact ⟨h.1.trans ⟨he,hp,fun k hk _ => hf k hk⟩,stores_frame x h.2 hf⟩


theorem accept_sem (I : Array Word) (M : Mem)
    (hz : XB.mem6B ≤ M.size) {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I M test)
    (j : Nat) (v : St) (hj : j < domainSize l) (hv : Inv v.M) (h : Collected x ok M j v.M)
    (hp : rd v.M cursor = toWord j) :
    Collected x ok M (j+1) (semXIR I (acceptRow l test) v).M := by
  let i : Fin (domainSize l) := ⟨j,hj⟩
  let u := semXIR I test v
  obtain ⟨he,hf,hb,hx,hpos⟩ := good i v hv h.1 hp
  have hu : Inv u.M := inv_sem I safe.1 hv
  have ht : Collected x ok M j u.M := collected_stable x ok M j v.M u.M h (size_sem I test v) he hf
  have hz' : XB.mem6B ≤ u.M.size := ht.1.1.symm ▸ hz
  change rd u.M 208 ≠ 0 ↔ ok i = true at hb
  rw [acceptRow,semXIR_seq,semXIR]
  by_cases hy : ok i = true
  · rw [ite_eq_right (hb.mpr hy)]
    refine ⟨ht.1.trans (retain_outside l I u hu hz' ht.2.1 (chosen_bound x ok j)),?_⟩
    rw [chosen_next x ok j hj]
    change Stores x (semXIR I (retain l) u).M
      (if ok i = true ∧ _ then _ else _)
    simp only [hy,true_and]
    exact retain_stores x l I u hu hz' ht.2 (chosen_bound x ok j) i (hx hy) hpos
  · have hn := not_not.mp (mt hb.mp hy)
    rw [ite_eq_left hn,empty_block]
    refine ⟨ht.1,?_⟩
    rw [chosen_next x ok j hj,ite_eq_right (fun k => hy k.1)]
    exact ht.2


theorem collect_run (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test) :
    let v := semXIR I (collect l test) s
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M (Select.pick x ok (List.finRange _) (quota l)) := by
  let u := semXIR I resetRows s
  obtain ⟨hu,he,hc⟩ := reset_sem I s hs hz
  have h0 : Collected x ok s.M 0 u.M := by
    refine ⟨he,?_⟩
    simp [Stores,chosen,Select.pick,Select.scan]
    exact hc

  obtain ⟨hw,_,_,_,hc'⟩ := (accept_safe l safe).1
  obtain ⟨hv,⟨hout,hstore⟩,_⟩ := scan_run I l _ hw hc'
    _ (collected_stable x ok s.M) (accept_sem x ok I s.M hz safe good) u hu h0
  refine ⟨hv,hout,?_⟩
  unfold chosen at hstore
  rw [List.take_of_length_le (by simp)] at hstore
  exact hstore
end Lvm6.Balanced.Rows

end ScopePackedCollect

section ScopePackedExtGrid




-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (horner horner_sum)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- The decoder stores coefficients in ascending order. Walk backwards
from the end, multiplying by the current grid point in register 185. -/
def startEval (p n : Nat) : XIR := .blk [
  .const 32 0, .const 33 (toWord (p+n)), .const 35 (toWord n)]
def stepOps : List SOp := [.op .sub 33 33 cOne, .ld 34 33, .mul 32 32 185, .op .xor 32 32 34]
def scalarEval (p n : Nat) : XIR :=
  .seq (startEval p n) (.loopK 36 35 (toWord n) (sIR stepOps))

theorem step_ok : ∀ o ∈ stepOps, o.Ok := by simp [stepOps,SOp.Ok,Trk,cOne,regs]

theorem scalar_static (p n : Nat) (hn : n < 2^64) :
    WF (scalarEval p n) ∧ NoLoopT (scalarEval p n) ∧ hasOut (scalarEval p n) = false ∧
    sizeIR (scalarEval p n) = 38 ∧ (∀ t, cost (scalarEval p n) t = 14+24*n) ∧
    ∀ z, 36 < z → ¬ Writes (scalarEval p n) z := by
  have hf (z : Nat) (hz : 34 < z) : ¬ Writes (sIR stepOps) z := by
    simp [writes_sIR_iff,stepOps,SOp.Wr,SOp.dst,SOp.isMul]; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [scalarEval,startEval,WF,Prim.dst,wf_sIR _ step_ok,hf 36 (by decide),cTmp,regs]
  · simp [scalarEval,startEval,NoLoopT,noLoopT_sIR]
  · simp [scalarEval,startEval,hasOut,hasOut_sIR]
  · simp [scalarEval,startEval,sizeIR,sizeIR_sIR,stepOps,sSize,blkSteps]
  · intro t; simp [scalarEval,startEval,cost,cost_sIR,stepOps,sCost,blkSteps,toNat_toWord hn]; omega
  · intro z hz; simp [scalarEval,startEval,Writes,Prim.dst,cTmp,hf z (by omega)]; omega

theorem scalar_step (I : Array Word) (s : St) (hs : Inv s.M) {a : Nat}
    (hp : rd s.M 33 = toWord (a+1)) (hl : regs ≤ a) (hb : a+1 < 2^64) :
    let t := semXIR I (sIR stepOps) s
    Inv t.M ∧ rd t.M 33 = toWord a ∧ rd t.M 185 = rd s.M 185 ∧
    rdK t.M 32 = rdK s.M 32 * rdK s.M 185 + rdK s.M a ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have sub : XOp.sub.eval (toWord (a+1)) (toWord 1) = toWord a := sub_toWord hb (by omega)
  have ht := toNat_toWord (by omega : a < 2^64)
  have ld : sLd (rd s.M) stepOps (rd s.M) := by
    simp [stepOps,sLd,SOp.LdOk,SOp.step,hp,hone,sub,ht,hl]
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs step_ok (fun _ _ => rfl) (fun _ _ => rfl) ld
  refine ⟨hi,?_,?_,?_,hf⟩
  · rw [hr 33 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step,hp,hone,sub]
  · rw [hr 185 (by simp [Trk,regs])]; simp [stepOps,sRun,SOp.step]
  · unfold Lvm.X.rdK
    rw [hr 32 (by simp [Trk,regs])]
    simp [stepOps,sRun,SOp.step,hp,hone,sub,ht,eval_xor,wK_xor,mulKW_spec]

def Evaluating (p n : Nat) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 33 = toWord (p+n-j) ∧ rd v.M 185 = rd M 185 ∧
  rdK v.M 32 = horner (fun i => rdK M (p+(n-1-i))) (rdK M 185) j ∧
  ∀ z, regs ≤ z → rd v.M z = rd M z

theorem eval_step (p n : Nat) (M : Mem) (I : Array Word) (hl : regs ≤ p) (hb : p+n < 2^64)
    (j : Nat) (v : St) (hj : j < n) (h : Evaluating p n M j v) :
    Evaluating p n M (j+1) (decS 36 (semXIR I (sIR stepOps) v)) := by
  obtain ⟨hi,hp,hx,he,hf⟩ := h
  rw [show p+n-j = p+(n-1-j)+1 by omega] at hp
  obtain ⟨ht,ha,hg,hk,hw⟩ := scalar_step I v hi hp (by omega) (by omega)
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans (hg.trans hx),?_,?_⟩
  · rw [rd_decS (by decide),ha,show p+n-(j+1) = p+(n-1-j) by omega]
  · refine (congrArg wK (rd_decS (by decide : 36 ≠ 32) _)).trans (hk.trans ?_)
    rw [he,show rdK v.M 185 = rdK M 185 from congrArg wK hx,
      show rdK v.M (p+(n-1-j)) = rdK M (p+(n-1-j)) from congrArg wK (hf _ (by omega)),horner]
  · intro z hz
    exact (rd_decS (by unfold regs at hz; omega) _).trans ((hw z hz).trans (hf z hz))

theorem eval_entry (p n : Nat) (M : Mem) (a : St) (ha : Inv a.M)
    (h : rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧ ∀ z, 35 < z → rd a.M z = rd M z) :
    Evaluating p n M 0 ⟨entryK 36 35 (toWord n) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.1
  · rw [entryK_frame _ (by decide) (by decide)]; exact h.2.2 _ (by decide)
  · rw [Lvm.X.rdK,entryK_frame _ (by decide) (by decide),h.1,horner]; rfl
  · intro z hz
    unfold regs at hz
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact h.2.2 z (by omega)

theorem scalar_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (scalarEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (rdK s.M 185) ∧ ∀ z, 36 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (startEval p n) s
  have ha : Inv a.M := inv_sem I (by simp [startEval,WF,Prim.dst]) hs
  have h : rd a.M 35 = toWord n ∧ rd a.M 32 = 0 ∧ rd a.M 33 = toWord (p+n) ∧
      ∀ z, 35 < z → rd a.M z = rd s.M z := by
    unfold a startEval
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [show z ≠ 32 by omega,show z ≠ 33 by omega,show z ≠ 35 by omega]
  have hn : n < 2^64 := by omega
  obtain ⟨ht,_,_,he,hf⟩ := loopK_run I (c := 36) (n := 35) (sIR stepOps) (Evaluating p n s.M)
    a ha (by decide) (by decide) (by decide) h.1 hn (eval_entry p n s.M a ha h.2)
    (eval_step p n s.M I hl hb)
  refine ⟨ht,he.trans ?_,?_⟩
  · rw [horner_sum,eval_eq_sum_range' hd]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show n-1-(n-1-i) = i by omega,hc i this]
  · intro z hz
    by_cases hr : z < regs
    · obtain ⟨hw,_,_,_,_,hk⟩ := scalar_static p n hn
      exact frame I _ s hw hs z hr (hk z hz)
    · exact hf z (by omega)

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Lvm6.Subfield32.Machine Lvm6.Subfield32
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def encodedEval (p n : Nat) : XIR := .seq (copyPoint 185 186) (scalarEval p n)

theorem basis_fixed (d : Nat) : ∀ gs, NoLoopT (basisCode d gs)
  | [] => by simp [basisCode,NoLoopT]
  | g::gs => by simp [basisCode,NoLoopT,basis_fixed d gs]

theorem encoded_static (p n : Nat) (hn : n < 2^64) :
    WF (encodedEval p n) ∧ NoLoopT (encodedEval p n) ∧ hasOut (encodedEval p n) = false ∧
    sizeIR (encodedEval p n) = 1914 ∧ (∀ t, cost (encodedEval p n) t = 1890+24*n) ∧
    ∀ z, 185 < z → ¬ Writes (encodedEval p n) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scalar_static p n hn
  have count : gates.length = 156 := by decide
  refine ⟨⟨copyPoint_wf _ _ (by decide),hw⟩,?_,?_,?_,?_,?_⟩
  · simp [encodedEval,copyPoint,NoLoopT,basis_fixed,hl]
  · simp [encodedEval,copyPoint,hasOut,Lvm6.Subfield32.Frame.basis_free,ho]
  · simp [encodedEval,copyPoint,sizeIR,blkSteps,basis_size,count,hz]
  · intro t; simp [encodedEval,copyPoint,cost,blkSteps,basis_cost,count,hc]; omega
  · intro z hh
    refine not_or.mpr ⟨?_,hf z (by omega)⟩
    simp [copyPoint,Writes,Prim.dst,basis_no_write 185 z (by omega) (by omega) (by omega)]
    omega

theorem encoded_sem (p n : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+n < 2^64) (P : K[X]) (hd : P.natDegree < n)
    (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (encodedEval p n) s
    Inv t.M ∧ rdK t.M 32 = P.eval (Lvm6.Subfield32.point (rd s.M 186).toNat) ∧
    ∀ z, 185 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (copyPoint 185 186) s
  have ha : Inv a.M := inv_sem I (copyPoint_wf _ _ (by decide)) hs
  have hf (z : Nat) (h : 185 < z) : rd a.M z = rd s.M z :=
    copyPoint_frame _ _ _ (by decide) (by decide) (.inr (by omega)) (by omega) I s hs
  have pt : rdK a.M 185 = Lvm6.Subfield32.point (rd s.M 186).toNat :=
    congrArg wK (copyPoint_eq 185 186 (by decide) (by decide) I s hs)
  have hc' (j : Nat) (hj : j < n) : rdK a.M (p+j) = P.coeff j :=
    (congrArg wK (hf _ (by unfold regs at hl; omega))).trans (hc j hj)
  obtain ⟨hi,he,hg⟩ := scalar_sem p n I a ha hl hb P hd hc'
  rw [pt] at he
  rw [encodedEval,semXIR_seq]
  exact ⟨hi,he,fun z hz => (hg z (by omega)).trans (hf z hz)⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Save the evaluation, advance the output pointer and move to the next grid point. -/
def gridStore : XIR := .seq (.store 187 32) (.seq (Samples.inc 187) (Samples.inc 186))

theorem gridStore_static :
    WF gridStore ∧ NoLoopT gridStore ∧ hasOut gridStore = false ∧ sizeIR gridStore = 9 ∧
    (∀ t, cost gridStore t = 8) ∧ ∀ z, 187 < z → ¬ Writes gridStore z := by
  simp [gridStore,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem gridStore_sem (I : Array Word) (s : St) (hs : Inv s.M) {q i : Nat}
    (hq : rd s.M 187 = toWord q) (hi : rd s.M 186 = toWord i)
    (hl : regs ≤ q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I gridStore s
    Inv t.M ∧ rd t.M 187 = toWord (q+1) ∧ rd t.M 186 = toWord (i+1) ∧
    rdK t.M q = rdK s.M 32 ∧ ∀ z, 187 < z → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I (.store 187 32) s
  let b := semXIR I (Samples.inc 187) a
  obtain ⟨ea,fa,ia⟩ := store_sem I s hs (v := 32) (by decide) (by decide) hq hl hb hz
  unfold regs at hl
  have ptr : rd a.M 187 = toWord q := (fa 187 (by omega) (by decide)).trans hq
  obtain ⟨ib,eb,fb⟩ := Samples.inc_sem I a ia (by decide) (by decide) ptr
  have idx : rd b.M 186 = toWord i :=
    (fb 186 (by decide)).trans ((fa 186 (by omega) (by decide)).trans hi)
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I b ib (by decide) (by decide) idx
  dsimp only [gridStore,semXIR_seq]
  refine ⟨it,(ft 187 (by decide)).trans eb,et,?_,?_⟩
  · exact congrArg wK ((ft q (by omega)).trans ((fb q (by omega)).trans ea))
  · intro z h1 h2
    exact (ft z (by omega)).trans ((fb z (by omega)).trans (fa z h2 (by unfold cTmp; omega)))

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def openGrid (A m : Nat) : XIR := .blk [
  .const 186 (toWord 0),.const 187 (toWord A),.const 188 (toWord m)]
def evaluatePoint (p n : Nat) := XIR.seq (encodedEval p n) gridStore
def grid (p n A m : Nat) : XIR :=
  .seq (openGrid A m) (.loopK 189 188 (toWord m) (evaluatePoint p n))

theorem grid_static (p n A m : Nat) (hn : n < 2^64) (hm : m < 2^64) :
    WF (grid p n A m) ∧ NoLoopT (grid p n A m) ∧ hasOut (grid p n A m) = false ∧
    sizeIR (grid p n A m) = 1941 ∧ (∀ t, cost (grid p n A m) t = 14+m*(1902+24*n)) ∧
    ∀ z, 189 < z → ¬ Writes (grid p n A m) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := encoded_static p n hn
  obtain ⟨aw,al,ao,az,ac,af⟩ := gridStore_static
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [grid,openGrid,evaluatePoint,WF,Prim.dst,hw,aw,Writes,hf 189 (by decide),af 189 (by decide),cTmp,regs]
  · simp [grid,openGrid,evaluatePoint,NoLoopT,hl,al]
  · simp [grid,openGrid,evaluatePoint,hasOut,ho,ao]
  · simp [grid,openGrid,evaluatePoint,sizeIR,blkSteps,hz,az]
  · intro t; simp [grid,openGrid,evaluatePoint,cost,blkSteps,hc,ac,toNat_toWord hm]; ring
  · intro z hz'; simp [grid,openGrid,evaluatePoint,Writes,cTmp,Prim.dst,hf z (by omega),af z (by omega)]; omega

structure GridState (A : Nat) (P : K[X]) (M : Mem) (i : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  point : rd s.M 186 = toWord i
  cursor : rd s.M 187 = toWord (A+i)
  output : ∀ j < i, rdK s.M (A+j) = P.eval (Lvm6.Subfield32.point j)
  keep : ∀ z, 189 < z → (z < A ∨ A+i ≤ z) → rd s.M z = rd M z

theorem grid_entry (A m : Nat) (P : K[X]) (M : Mem) (a : St) (ha : Inv a.M)
    (size : a.M.size = M.size) (hp : rd a.M 186 = toWord 0) (hc : rd a.M 187 = toWord A)
    (hf : ∀ z, 189 < z → rd a.M z = rd M z) :
    GridState A P M 0 ⟨entryK 189 188 (toWord m) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK,size]
  · rw [entryK_frame _ (by decide) (by decide)]; exact hp
  · rw [entryK_frame _ (by decide) (by decide)]; exact hc
  · intro z hz _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]; exact hf z hz

theorem grid_step (p n A m : Nat) (P : K[X]) (M : Mem) (I : Array Word)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ M.size)
    (hd : P.natDegree < n) (hc : ∀ j < n, rdK M (p+j) = P.coeff j)
    (i : Nat) (s : St) (hi : i < m) (h : GridState A P M i s) :
    GridState A P M (i+1) (decS 189 (semXIR I (evaluatePoint p n) s)) := by
  let a := semXIR I (encodedEval p n) s
  have coeff (j : Nat) (hj : j < n) : rdK s.M (p+j) = P.coeff j :=
    (congrArg wK (h.keep (p+j) (by unfold regs at hl; omega) (.inl (by omega)))).trans (hc j hj)
  obtain ⟨ha,he,hf⟩ := encoded_sem p n I s h.inv hl (by omega) P hd coeff
  have size : a.M.size = M.size := (size_sem I (encodedEval p n) s).trans h.size
  obtain ⟨ht,hq,hx,hv,hg⟩ := gridStore_sem I a ha ((hf 187 (by decide)).trans h.cursor)
    ((hf 186 (by decide)).trans h.point) (by omega) (by omega) (by omega)
  rw [evaluatePoint,semXIR_seq]
  unfold regs at hl
  refine ⟨inv_decS ht (by decide),?_,(rd_decS (by decide) _).trans hx,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),hq,Nat.add_assoc]
  · intro j hj
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases eq : j = i
    · subst j
      have pt : (rd s.M 186).toNat = i := by rw [h.point,toNat_toWord (by omega)]
      rw [pt] at he
      exact hv.trans he
    · rw [hg _ (by omega) (by omega),hf _ (by omega)]
      exact h.output j (by omega)
  · intro z hz' ho
    rw [rd_decS (by omega),hg z (by omega) (by omega),hf z (by omega)]
    exact h.keep z hz' (by omega)

theorem grid_sem (p n A m : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hp : p+n ≤ A) (hb : A+m < 2^64) (hz : A+m ≤ s.M.size)
    (P : K[X]) (hd : P.natDegree < n) (hc : ∀ j < n, rdK s.M (p+j) = P.coeff j) :
    let t := semXIR I (grid p n A m) s
    Inv t.M ∧ (∀ j < m, rdK t.M (A+j) = P.eval (Lvm6.Subfield32.point j)) ∧
    ∀ z, 189 < z → (z < A ∨ A+m ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (openGrid A m) s
  have ha : Inv a.M := inv_sem I (by simp [openGrid,WF,Prim.dst]) hs
  have he : rd a.M 186 = toWord 0 ∧ rd a.M 187 = toWord A ∧ rd a.M 188 = toWord m ∧
      ∀ z, 189 < z → rd a.M z = rd s.M z := by
    unfold a openGrid
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz'; simp [show z ≠ 186 by omega,show z ≠ 187 by omega,show z ≠ 188 by omega]
  have h0 := grid_entry A m P s.M a ha (size_sem I (openGrid A m) s) he.1 he.2.1 he.2.2.2
  have h := loopK_run I (c := 189) (n := 188) (evaluatePoint p n) (GridState A P s.M)
    a ha (by decide) (by decide) (by decide) he.2.2.1 (by omega) h0 (grid_step p n A m P s.M I hl hp hb hz hd hc)
  exact ⟨h.inv,h.output,h.keep⟩

end Lvm6.Balanced.Basis

end ScopePackedExtGrid

section ScopePackedCoordinate


namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
open Adaptive.DensePruning
def Local (p : XIR) : Prop :=
  WF p ∧ Lo p ∧ NoLoopT p ∧ hasOut p = false ∧ ¬ Writes p 209 ∧ ¬ Writes p crP
def addresses (l : Fin 3) : List Prim :=
  [.const 188 (toWord 4),.op .divu 189 crP 188,.op .remu 190 crP 188,
   .const 191 (toWord 5),.op .mul 189 191 189,.const 191 (toWord (DomainLog.base l.val)),
   .op .add 189 191 189,.op .add 190 189 190,.op .add 189 189 188]

def coordinate (l : Fin 3) : XIR := .seq (.blk (addresses l)) (.seq (.load 187 190) (.load 192 189))
theorem address_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^64) :
    let v := semXIR I (.blk (addresses l)) s
    rd v.M 190 = toWord (DomainLog.slot l.val (j/4)+j%4) ∧
    rd v.M 189 = toWord (DomainLog.slot l.val (j/4)+4) := by
  dsimp only
  rw [kc_blk_rd (by simp [addresses,Prim.dst]) I s hs.1]
  simp [addresses,kcEval,kcStep,upd,show crP ≠ 188 by decide,show crP ≠ 189 by decide,
    hpos,divu_toWord hj (by decide : 4 < 2^64),remu_toWord hj (by decide : 4 < 2^64),
    mul_toWord,add_toWord,DomainLog.slot]

theorem coord_static (l : Fin 3) : Local (coordinate l) ∧ sizeIR (coordinate l) = 21 ∧
    ∀ t, cost (coordinate l) t = 21 := by
  simp [coordinate,addresses,Local,WF,Lo,NoLoopT,hasOut,Writes,Prim.dst,regs,crP,sizeIR,cost,blkSteps]

theorem coord_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < domainSize l) :
    let v := semXIR I (coordinate l) s
    (if (rd v.M 192).toNat = 1 then some (rd v.M 187).toNat else none) = DomainLog.point s.M l.val j ∧
    ∀ k < 187, rd v.M k = rd s.M k := by
  let u := semXIR I (.blk (addresses l)) s
  have hw := (coord_static l).1.1
  have hl := (coord_static l).1.2.1
  have hu : Inv u.M := inv_sem I hw.1 hs

  have hsmall := hj.trans_le (show domainSize l ≤ 2^23 by fin_cases l <;> decide)
  obtain ⟨ha,hb⟩ := address_sem l I s hs hpos (by omega)
  obtain ⟨h1,h2,h3⟩ := DomainLog.slot_bounds l.isLt (show j/4 < 2^21 by omega)
  unfold XB.mem6B at h3
  obtain ⟨hx,hf,ht⟩ := load_sem I u hu (d := 187) (by decide) (by decide) ha (by omega)
  obtain ⟨hy,hg,_⟩ := load_sem I _ ht (d := 192) (by decide) (by decide)
    ((hf 189 (by decide)).trans hb) (by omega)
  dsimp only
  constructor
  · rw [coordinate,semXIR_seq,semXIR_seq,hy,hg 187 (by decide),hx,
      hf _ (by unfold regs at h1; omega),hframe I _ s hl.1 _ (by omega),hframe I _ s hl.1 _ (by omega)]
    rfl
  · intro k hk
    exact frame I _ s hw hs k (by unfold regs; omega) (by
      simp [coordinate,addresses,Writes,Prim.dst]; omega)
end Lvm6.Balanced.Rows

end ScopePackedCoordinate

section ScopePackedRawFetch


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 260000
variable {c : Digest} {π : Proof} {L : Log}


def Matches (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) (k : Nat) :=
  keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) =
    toWord (if i < l.count then 0 else 2) :: hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem matching_size (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) (h : l.Matches r i t k) :
    L[k].1.size = if i < l.count then 69 else 261 := by
  simp only [Matches,keyPrefixT,crTape,List.cons.injEq] at h
  have st := h.1
  rw [tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk] at st
  have ht := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := sortTagLen_lt L[k].1.size; omega),
      toNat_toWord (by split <;> decide)] at ht
  split at ht
  next hi => rw [ite_eq_left hi]; exact (sortTagLen_eq_mchg (st := 0) (by decide) _).mp ht
  next hi => rw [ite_eq_right hi]; exact (sortTagLen_eq_mchg (st := 2) (by decide) _).mp ht

-- Prefix-only lookup, including malformed inputs with a matching sort key.
def keyMatch (l : Layer) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < l.count then 69 else 261) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ∧
    lanes (trimMchg (l.width i) e.2) = packBytes t.toList)

def firstKey (l : Layer) (pre : Log) (i : Nat) (t : Digest) :=
  pre.find? (l.keyMatch i t)

theorem matches_iff (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) :
    l.Matches r i t k ↔ l.keyMatch i t L[k] = true := by
  rw [keyMatch,decide_eq_true_eq]
  have helper (sz : L[k].1.size = if i < l.count then 69 else 261) :
      mchgHdrKey (crTape c π L) (toWord (posE4 r.start L k)) = mchgHdr5OfQuery L[k].1 := by
    rw [crTape,mchgHdrKey_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,
      ite_eq_left (by rw [sz]; split <;> decide)]
  constructor
  · intro h
    have sz := matching_size l r i t hk h
    simp only [Matches,keyPrefixT,List.cons.injEq] at h
    exact ⟨sz,(helper sz).symm.trans h.2.1,
      (tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i h.2.1).symm.trans h.2.2⟩
  · rintro ⟨sz,hdr,ans⟩
    have key := (helper sz).trans hdr
    simp only [Matches,keyPrefixT,List.cons.injEq]
    refine ⟨?_,key,(tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i key).trans ans⟩
    rw [crTape,tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,sz]
    split <;> rfl

theorem firstKey_hit (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < r.cutoff) (h : l.Matches r i t k)
    (first : ∀ j < k, ¬ l.Matches r i t j) :
    l.firstKey (L.take r.cutoff) i t = some (L[k]'(lt_trans hk r.hc)) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(matches_iff l r i t _).mp h,k,by rw [List.length_take]; exact lt_min hk (lt_trans hk r.hc),
    List.getElem_take,?_⟩
  intro j hj
  rw [List.getElem_take]
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun e => first j hj ((matches_iff l r i t _).mpr e))

theorem firstKey_miss (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    (miss : l.Missing r i t) : l.firstKey (L.take r.cutoff) i t = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact fun h => miss j (lt_min_iff.mp hj).1 ((matches_iff l r i t _).mpr h)

theorem seek_match (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready r (l.leaf p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.nodeTag i) (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (k : Nat) (hk : k < r.cutoff) (matchKey : l.Matches r i t k)
    (first : ∀ j < k, ¬ l.Matches r i t j) :
    let v := semXIR (crTape c π L) (l.seek shift tag st r.base r.slot) s
    ∃ b < L.length, rd v.M rLo = toWord b ∧ rd v.M rFd = 1 ∧
      r.index b = toWord (posE4 r.start L k) := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.nodeTag i)
  have wf := (address_static l shift (l.nodeTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.nodeTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < l.count then 0 else 2
  have bound : st ≤ 2 := by unfold st; split <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).2 k hk matchKey first
  rw [seek,semXIR_seq]
  exact res

theorem fetch_split (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (t : Digest) (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else 2) :
    (l.firstKey (L.take r.cutoff) i t = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes t →
      rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0) ∨
    ∃ k, ∃ hk : k < L.length, l.firstKey (L.take r.cutoff) i t = some L[k] ∧ L[k].1.size = (if i < l.count then 69 else 261) ∧
      ∀ s : St, Ready r (l.leaf p) s → target s = lanes t →
        let u := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
        Ready r (l.leaf p) u ∧ rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  classical
  by_cases miss : l.Missing r i t
  · exact .inl ⟨firstKey_miss l r i t miss,fun s h ht => fetch_missing l r p shift i hp hshift hid s h t ht tag htag st hst miss⟩
  have ex : ∃ k, k < r.cutoff ∧ l.Matches r i t k := by
    by_contra! h
    exact miss h
  let k := Nat.find ex
  obtain ⟨hk,matchKey⟩ := Nat.find_spec ex
  have first : ∀ j < k, ¬ l.Matches r i t j := fun j hj hm =>
    Nat.find_min ex hj ⟨lt_trans hj hk,hm⟩
  refine .inr ⟨k,lt_trans hk r.hc,firstKey_hit l r i t hk matchKey first,matching_size l r i t (lt_trans hk r.hc) matchKey,?_⟩
  intro s h ht
  obtain ⟨b,hb,hlo,hfd,hix⟩ := seek_match l r p shift i hp hshift hid s h t ht tag htag st hst k hk matchKey first
  let I := crTape c π L
  let a := l.seek shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek_static l shift tag st r.base r.slot 0).1
  have lo : LoK a := ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP,crOk,crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx
    · simp only [a,seek,Writes,not_or]
      refine ⟨(address_static l shift tag 0).2.2.2.2.2 x ?_ ?_,nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx <;>
        rcases hx with rfl|rfl|rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx,hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by unfold k; omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP,crOk,crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx'
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx'
      rcases hx' with rfl|rfl|rfl <;> simp +decide [crGet,Writes,Prim.dst]
  dsimp only
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm,?_,(low' crSep (by simp)).trans h.sep,?_,
    (low' crP (by simp)).trans h.position,(low' crOk (by simp)).trans h.ok⟩,hx,hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

end Packed674.Layer

end ScopePackedRawFetch

section ScopePackedPull

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 10000
def pull : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (pull n) (.seq (.blk [.const 183 (toWord (1+n)),.op .add 183 crX 183])
    (.input (150+n) 183))
def tape (I : Array Word) (x : Word) (k : Nat) := I.getD (x + toWord (1+k)).toNat 0

theorem pull_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    (n : Nat) (hn : n ≤ 33) (i : Nat) (hi : i ≠ 183) :
    rd (semXIR I (pull n) s).M i =
    if 150 ≤ i ∧ i < 150+n then tape I (rd s.M crX) (i-150) else rd s.M i := by
  induction n generalizing i with
  | zero => simp [pull,semXIR,runPrims]
  | succ n ih =>
    let t := semXIR I (pull n) s
    let a : List Prim := [.const 183 (toWord (1+n)),.op .add 183 crX 183]
    let u := semXIR I (.blk a) t
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have hx : rd t.M crX = rd s.M crX := by simpa [t,crX] using ih (by omega) crX (by decide)
    have hu : rd u.M = upd (rd t.M) 183 (rd s.M crX + toWord (1+n)) := by
      unfold u
      rw [kc_blk_rd (by simp [a,Prim.dst,crX]) I t ht]
      funext j
      by_cases hj : j = 183 <;> simp [kcEval,a,kcStep,upd,XOp.eval,hx,hj,show crX ≠ 183 by decide]
    change rd (Prim.run u.M (.const (150+n) (I.getD (rd u.M 183).toNat 0))) i = _
    rw [rd_run_kcStep _ _ (by simp [Prim.dst,u,size_sem]; unfold regs at ht; omega),hu]
    have hu' : upd (rd t.M) 183 (rd s.M crX + toWord (1+n)) 183 = rd s.M crX + toWord (1+n) := by
      simp [upd]
    rw [hu']
    simp only [kcStep,upd,ite_eq_right hi,t,ih (by omega) i hi]
    split_ifs <;> first | rfl | omega | (unfold tape; congr 4; omega)
theorem pull_static (n : Nat) (hn : n ≤ 33) : Local (pull n) ∧ sizeIR (pull n) = 1+6*n ∧
    ∀ t, cost (pull n) t = 1+6*n := by
  induction n with
  | zero => simp [pull,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨⟨hw,hl,hn',ho,hp,hj⟩,hz,hc⟩ := ih (by omega)
    unfold crP at hj
    simp [pull,Local,WF,Lo,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,Prim.dst,regs,crP,
      hw,hl,hn',ho,hp,hj,hz,hc]
    omega
end Lvm6.Balanced.Rows

end ScopePackedPull

section ScopePackedExtInitFrame


open private Lvm.Bip.stepIRT_sem Lvm.Bip.passIR4T_sem from BipartiteIndex

namespace Lvm.Bip
open RecursionFast Lvm.X Multiproof.TruncatedMerkle
open Lvm6.Params17BS (mchgBytes mchgWidthCode mchgWidthValid logCapBits)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

-- Specialize the invariant of idxIR4TDyn_eq_and_bounds to an arbitrary
-- heap cell below the two merge buffers. Its value need not be a pointer.
theorem idxIR4T_below {bX cell pL : ℕ} (hpR : regs ≤ cell) (hpB : cell < bX)
    (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (_hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    : Lvm.X.rd (semXIR (extractorInput c π L).toArray (idxIR4T bX pL) s).M cell =
        Lvm.X.rd s.M cell := by
  set I := (extractorInput c π L).toArray with hI
  have hbX : regs ≤ bX := by omega
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L; rwa [entries_length, ← entryOff_length] at this
  have hn : I.getD pL 0 = toWord L.length := by rw [hI, getD_toArray]; exact tape_getD_posL4 c π L hs
  have hn2 : L.length < 2 ^ 62 := by (clear * - hs ht hend h5; omega)
  have hWalkPL : Lvm.X.rd (semXIR I (walkIR4 bX pL) s).M cell = Lvm.X.rd s.M cell := by
    -- `walkIR4 bX pL` only stores at `bX + k` for `k < L.length`, never at `cell < bX`
    have hprePL : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M cell = Lvm.X.rd s.M cell := by
      rw [hframe I _ s (by simp +decide [walkPre4, readAt, Lo, Prim.dst, regs, rP, rXA, rA, rN]) cell hpR]
    have hpreXA : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rXA = toWord bX := by
      have hs0 := hM.1; simp only [regs] at hs0
      simp only [walkPre4, readAt, semXIR_seq, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
      rw [rd_set_ne (by decide), rd_set_ne (by decide), rd_set_self (by simp only [size_set, rXA]; omega)]; rfl
    have hpreN : Lvm.X.rd (semXIR I (walkPre4 bX pL) s).M rN = toWord L.length := by
      rw [walkPre4, rd_seq_readAt I _ s (by simp +decide [WF, Prim.dst, rP, rXA]) hM (by decide) (by omega), hn]
    have hMw0 := inv_sem I (P := walkPre4 bX pL) (by simp +decide [walkPre4, readAt, WF, Prim.dst, rP, rXA, rA, rN]) hM
    have hz0 : (semXIR I (walkPre4 bX pL) s).M.size = s.M.size := size_sem ..
    rw [walkIR4, semXIR_seq]
    generalize semXIR I (walkPre4 bX pL) s = s0 at hprePL hpreXA hpreN hMw0 hz0
    have hs0 := hMw0.1; simp only [regs] at hs0
    have hloop : ∀ (m : ℕ) (st : St) (k : ℕ), Inv st.M → st.M.size = s.M.size →
        Lvm.X.rd st.M rXA = toWord (bX + k) → k + m ≤ L.length → Lvm.X.rd st.M cell = Lvm.X.rd s.M cell →
        Lvm.X.rd (iterL (semXIR I walkBody) rCW m st).M cell = Lvm.X.rd s.M cell := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st k hMs hstz hXA hkm hP'
        have hloB : Lo (.seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5,
            .op .add rP rP rKc, .op .add rXA rXA cOne]))) := by
          simp +decide [Lo]
        have hPL' : Lvm.X.rd (semXIR I walkBody st).M cell = Lvm.X.rd st.M cell := by
          rw [walkBody, semXIR_seq, hframe I _ _ hloB cell hpR]
          have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
            (by decide) (by decide) (i := cell) (by simp only [regs, cTmp] at hpR ⊢; omega)
          simpa [semXIR, show cell ≠ bX + k by omega] using hst
        have hwfB : WF walkBody := by simp +decide [walkBody, ceil8Ps, WF, rQL, rT1, rT2, rKc, rP, rXA]
        have hMs' := inv_sem I hwfB hMs
        have hXA' : Lvm.X.rd (semXIR I walkBody st).M rXA = toWord (bX + (k + 1)) := by
          have h1 : Lvm.X.rd (storeM st.M rXA rP) rXA = toWord (bX + k) := by
            have hst := rd_storeM (a := rXA) (v := rP) hMs hXA (by omega) (by omega) (by rw [hstz]; omega)
              (by decide) (by decide) (i := rXA) (by decide)
            rw [hst, ite_eq_right (by simp only [regs, rXA] at hbX ⊢; omega), hXA]
          have hMst : Inv (storeM st.M rXA rP) := inv_sem I (P := .store rXA rP) (by simp +decide [WF]) hMs
          let tailB : XIR := .seq (.input rQL rP) (.blk (ceil8Ps rT1 rQL ++ [.op .add rP rP rT1, .const rKc 5, .op .add rP rP rKc]))
          have hwfT : WF tailB := by simp +decide [tailB, ceil8Ps, WF, Prim.dst, rQL, rT1, rT2, rKc, rP]
          have hXA_t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M rXA = toWord (bX + k) :=
            (frame I tailB _ hwfT hMst rXA (by decide)
              (by simp +decide [tailB, Writes])).trans h1
          have hMt := inv_sem I hwfT (s := ⟨storeM st.M rXA rP, st.o⟩) hMst
          have hst_t := hMt.1; have hc1t : Lvm.X.rd (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M cOne = 1 := hMt.2 0 (by decide)
          simp only [regs] at hst_t
          have heqB : semXIR I walkBody st =
              semXIR I (.blk [.op .add rXA rXA cOne]) (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩) := by
            simp only [walkBody, tailB, semXIR_seq, semXIR, runPrims, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [heqB]
          simp only [semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run,
            rd_set_self (show rXA < (semXIR I tailB ⟨storeM st.M rXA rP, st.o⟩).M.size by change 77 < _; omega),
            hXA_t, hc1t, add_one_toWord, Nat.add_assoc]
        simp only [iterL]
        exact ih (decS rCW (semXIR I walkBody st)) (k + 1)
          (inv_decS hMs' (by decide)) (by rw [size_decS, size_sem, hstz])
          (by rw [rd_decS (by decide), hXA']) (by omega)
          (by rw [rd_decS (by simp only [rCW, regs] at hpR ⊢; omega), hPL', hP'])
    simp only [semXIR, rd_entryT (show rCW < s0.M.size by unfold rCW; omega), hpreN,
      toNat_toWord (show L.length < 2 ^ 64 by omega)]
    exact hloop L.length ⟨entryT rCW rN s0.M, s0.o⟩ 0
      (inv_of_frame hMw0 (size_entryT ..) (fun i hi => entryT_frame _ (by unfold rCW; omega)))
      (by rw [size_entryT, hz0])
      (by rw [entryT_frame _ (by decide), hpreXA]; rfl) (by omega)
      (by rw [entryT_frame _ (by simp only [rCW, regs] at hpR ⊢; omega), hprePL])
  have hPassPL : ∀ (sP : St) (S D w : ℕ), Inv sP.M → bX ≤ D → D + L.length < 2 ^ 64 →
      Lay S D L.length w sP.M.size →
      Lvm.X.rd sP.M rSrc = toWord S → Lvm.X.rd sP.M rDst = toWord D → Lvm.X.rd sP.M rW2 = toWord w →
      Lvm.X.rd sP.M rN = toWord L.length → Lvm.X.rd sP.M cell = Lvm.X.rd s.M cell →
      Lvm.X.rd (semXIR I (passIR4T pL) sP).M cell = Lvm.X.rd s.M cell := by
    intro sP S D w hMP hDbX hD64 hLayP hSrcP hDstP hWP hNP hPLP
    have hlo0 : Lo (passPre4 pL) := by simp +decide [passPre4, readAt, Lo, Prim.dst, regs, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hwf0 : WF (passPre4 pL) := by simp +decide [passPre4, readAt, WF, Prim.dst, rI, rIE, rJ, rJE, rKk, rA, rNS]
    have hM0 := inv_sem I hwf0 hMP
    have hPL0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M cell = Lvm.X.rd s.M cell := by rw [hframe I _ sP hlo0 cell hpR, hPLP]
    have hcnt0 : Lvm.X.rd (semXIR I (passPre4 pL) sP).M rNS = toWord L.length := by
      rw [passPre4, rd_seq_readAt I _ sP (by simp +decide [WF]) hMP (by decide) (by omega), hn]
    have hR0 : Regs (semXIR I (passPre4 pL) sP).M S D L.length w ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ := by
      have hsP := hMP.1; simp only [regs] at hsP
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [passPre4, readAt, semXIR, runPrims, List.foldl, Prim.run] <;>
      simp (disch := first | decide | (simp only [size_set, rI, rIE, rJ, rJE, rKk, rNS, rA]; omega)) only [rd_set_self, rd_set_ne] <;>
      first | exact hWP | exact hNP | exact hSrcP | exact hDstP | rfl
    have hH0 := hframe I _ sP hlo0
    have hz0 := size_sem I (passPre4 pL) sP
    have hloSw : Lo (.blk swapPs) := by simp +decide [Lo]
    rw [passIR4T, semXIR_seq, hframe I _ _ hloSw cell hpR, semXIR_seq]
    generalize semXIR I (passPre4 pL) sP = s0 at hM0 hPL0 hcnt0 hR0 hH0 hz0
    have hs0 := hM0.1; simp only [regs] at hs0
    have e : semXIR I (.loopT rCS rNS ⟨0, 1, 5⟩ stepIRT) s0 =
        iterL (semXIR I stepIRT) rCS L.length ⟨entryT rCS rNS s0.M, s0.o⟩ := by
      simp only [semXIR, rd_entryT (show rCS < s0.M.size by unfold rCS; omega), hcnt0,
        toNat_toWord (show L.length < 2 ^ 64 by omega)]
    rw [e]
    have hRel0 : Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) (entryT rCS rNS s0.M)
        ⟨0, 0, 0, 0, 0, 0, fun a => Lvm.X.rd sP.M (D + a)⟩ :=
      Lvm.X.Rel.set (M := s0.M) ⟨hM0, hR0, fun a _ => hH0 _ (le_trans hLayP.rS (by omega)),
        fun a _ => hH0 _ (le_trans hLayP.rD (by omega)), by simp [Bnd]⟩ (by decide) (by decide) (by decide) hLayP.rS hLayP.rD _
    have hloop : ∀ (m : ℕ) (st : St) (σ : MS), Lay S D L.length w st.M.size →
        Lvm.X.Rel S D L.length w (fun a => Lvm.X.rd sP.M (S + a)) st.M σ → σ.k + m = L.length →
        Lvm.X.rd st.M cell = Lvm.X.rd s.M cell →
        Lvm.X.rd (iterL (semXIR I stepIRT) rCS m st).M cell = Lvm.X.rd s.M cell := by
      intro m; induction m with
      | zero => intro _ _ _ _ _ h; exact h
      | succ m ih =>
        intro st σ hL' hR' hm' hP'
        obtain ⟨h1, h2⟩ := Lvm.Bip.stepIRT_sem I st hL' hR' (by omega)
        have hstepPL : Lvm.X.rd (semXIR I stepIRT st).M cell = Lvm.X.rd s.M cell := by
          have hlo1 : Lo (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨lo_blockIR, lo_flagsIR, lo_chooseIRT, by simp +decide [advIR, Lo, rAd, rI, rJ]⟩
          have hwf1 : WF (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) :=
            ⟨wf_blockIR, wf_flagsIR, wf_chooseIRT, by simp +decide [advIR, WF, rAd, rI, rJ]⟩
          have hM1 := inv_sem I hwf1 hR'.inv
          have hH1 := hframe I _ st hlo1 cell hpR
          have hsz1 : (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M.size = st.M.size := size_sem ..
          have hDst1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rDst = toWord D := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rDst :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rDst],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, rG, rH, rI, rIE, rJ, rJE, rDst],
                  not_or.mpr ⟨nw_chooseIRT rDst (by simp [regL]), by simp +decide [advIR, Writes, rAd, rI, rJ, rDst]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rDst (by decide) hnw).trans hR'.rg.D
          have hKk1 : Lvm.X.rd (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st).M rKk = toWord σ.k := by
            have hnw : ¬ Writes (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) rKk :=
              not_or.mpr ⟨by simp +decide [blockIR, minPs, Writes, rG, rH, rI, rIE, rJ, rJE, rV, rT1, rT2, rKc, rKk],
                not_or.mpr ⟨by simp +decide [flagsIR, Writes, rG, rH, rI, rIE, rJ, rJE, rKk],
                  not_or.mpr ⟨nw_chooseIRT rKk (by simp [regL]), by simp +decide [advIR, Writes, rAd, rI, rJ, rKk]⟩⟩⟩
            exact (frame I _ st hwf1 hR'.inv rKk (by decide) hnw).trans hR'.rg.k
          have hst : semXIR I stepIRT st =
              semXIR I tailIR (semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st) := by
            simp only [stepIRT, semXIR_seq]
          rw [hst]
          generalize semXIR I (.seq blockIR (.seq flagsIR (.seq chooseIRT advIR))) st = s1 at hM1 hH1 hsz1 hDst1 hKk1
          let pre : XIR := .seq (.load rV rAd) (.blk [.op .add rAd rDst rKk, .op .add rKk rKk cOne])
          have hlo2 : Lo pre := by simp +decide [pre, Lo, Prim.dst, regs, rAd, rKk]
          have hwf2 : WF pre := by simp +decide [pre, WF, Prim.dst, rAd, rKk]
          have hM2 := inv_sem I hwf2 hM1
          have hAd2 : Lvm.X.rd (semXIR I pre s1).M rAd = toWord (D + σ.k) := by
            have hs1 := hM1.1; simp only [regs] at hs1
            simp only [pre, semXIR, runPrims, List.foldl_cons, List.foldl_nil, Prim.run]
            simp (disch := first | decide | ((try simp only [size_set]); omega) | ((try simp only [size_set, rKc, rT1, rT2, rMkM, rTa, rTb, rKa, rKb, rHa, rHb, rQL, rAd, rX, rY, rPa, rPb, rG, rH, rF, rFd, rLo, rN, rHdr, crSep, cOne]); omega)) only [rd_set_self, rd_set_ne]; simp only [hDst1, hKk1, add_toWord]
          have hH2 := hframe I pre s1 hlo2 cell hpR
          have hsz2 : (semXIR I pre s1).M.size = st.M.size := (size_sem I pre s1).trans hsz1
          rw [show semXIR I tailIR s1 = semXIR I (.store rAd rV) (semXIR I pre s1) from by simp [tailIR, pre, semXIR_seq]]
          change Lvm.X.rd (storeM (semXIR I pre s1).M rAd rV) cell = Lvm.X.rd s.M cell
          have hstM := rd_storeM (a := rAd) (v := rV) hM2 hAd2 (le_trans hL'.rD (by omega)) (by omega)
            (by rw [hsz2]; have := hL'.sD; omega) (by decide) (by decide)
            (i := cell) (by simp only [regs, cTmp] at hpR ⊢; omega)
          rw [hstM, ite_eq_right (by omega), hH2, hH1, hP']
        simp only [iterL]
        exact ih _ _ (by rw [size_decS, size_sem]; exact hL') (h1.decS hL'.rS hL'.rD) (by rw [h2]; omega)
          (by rw [rd_decS (by simp only [rCS, regs] at hpR ⊢; omega), hstepPL])
    exact hloop L.length ⟨entryT rCS rNS s0.M, s0.o⟩ _ (by rw [size_entryT, hz0]; exact hLayP) hRel0 (by simp)
      (by rw [entryT_frame _ (by simp only [rCS, regs] at hpR ⊢; omega), hPL0])
  -- Induct over the 64 merge passes (abstracting `sW`, `sS`, `T` cleanly to avoid `whnf` unfolding `walkIR4`/`passIR4T`)
  have hMW : Inv (semXIR I (walkIR4 bX pL) s).M := inv_sem I (wf_walkIR4 bX pL) hM
  have hWsz : (semXIR I (walkIR4 bX pL) s).M.size = s.M.size := size_sem ..
  have hP0 : WF (sortPre4 bX pL) := by simp +decide [sortPre4, readAt, WF, Prim.dst, rN, rA, rW2, rSrc, rDst, rNP]
  have hlo0 : Lo (sortPre4 bX pL) := by simp +decide [Lo, sortPre4, readAt, Prim.dst, regs, rN, rA, rW2, rSrc, rDst, rNP]
  have sortFrame : ∀ (sW : St), Inv sW.M → sW.M.size = s.M.size → Lvm.X.rd sW.M cell = Lvm.X.rd s.M cell →
      Lvm.X.rd (semXIR I (sortIR4T bX pL) sW).M cell = Lvm.X.rd s.M cell := by
    intro sW hMW' hWsz' hWalkPL'
    have h0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rN = toWord L.length ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rW2 = toWord 1 ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rSrc = toWord bX ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rDst = toWord (bX + L.length) ∧
        Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M rNP = 64 := by
      have hN := rd_readAt I sW hMW' (d := rN) (pos := pL) (by decide) (by omega)
      have hM' := inv_sem I (P := readAt rN pL) (by simp +decide [readAt, WF, Prim.dst, rN, rA]) hMW'
      rw [hn] at hN; rw [sortPre4, semXIR_seq]
      generalize semXIR I (readAt rN pL) sW = s' at hN hM'
      have hs' := hM'.1; simp only [regs] at hs'
      simp only [semXIR, runPrims, List.foldl, Prim.run]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, rN, rW2, rSrc, rDst, rNP]; omega)) only [rd_set_self, rd_set_ne]
      · exact hN
      · rfl
      · rfl
      · rw [hN]; exact add_toWord _ _
    have hM0 := inv_sem I hP0 hMW'
    have hPL0 : Lvm.X.rd (semXIR I (sortPre4 bX pL) sW).M cell = Lvm.X.rd s.M cell := by
      rw [hframe I _ sW hlo0 cell hpR, hWalkPL']
    have hz0 : (semXIR I (sortPre4 bX pL) sW).M.size = s.M.size := by rw [size_sem, hWsz']
    have hLay : ∀ p, Lay (baseX4 bX L.length p) (baseX4 bX L.length (p + 1)) L.length (wseq L.length p) s.M.size := fun p => by
      have := wseq_le L.length p
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, this, wseq_pos (p := p)⟩ <;>
        unfold baseX4 <;> simp only [regs] at hbX ⊢ <;> split_ifs <;> omega
    have hPI_gen : ∀ (T : St), Inv T.M → T.M.size = s.M.size →
        Lvm.X.rd T.M rSrc = toWord (baseX4 bX L.length 0) →
        Lvm.X.rd T.M rDst = toWord (baseX4 bX L.length 1) →
        Lvm.X.rd T.M rW2 = toWord (wseq L.length 0) →
        Lvm.X.rd T.M rN = toWord L.length →
        Lvm.X.rd T.M cell = Lvm.X.rd s.M cell →
        ∀ p, Inv (iterL (semXIR I (passIR4T pL)) rCP p T).M ∧
          (iterL (semXIR I (passIR4T pL)) rCP p T).M.size = s.M.size ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rSrc = toWord (baseX4 bX L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rDst = toWord (baseX4 bX L.length (p + 1)) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rW2 = toWord (wseq L.length p) ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M rN = toWord L.length ∧
          Lvm.X.rd (iterL (semXIR I (passIR4T pL)) rCP p T).M cell = Lvm.X.rd s.M cell := by
      intro T hMT hszT hSrcT hDstT hWT hNT hPLT p
      induction p with
      | zero => exact ⟨hMT, hszT, hSrcT, hDstT, hWT, hNT, hPLT⟩
      | succ p ih =>
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih
        rw [iterL_succ']
        generalize iterL (semXIR I (passIR4T pL)) rCP p T = cur at i1 i2 i3 i4 i5 i6 i7 ⊢
        have hL := hLay p; rw [← i2] at hL
        obtain ⟨j1, j2, j3, j4, j5, -⟩ := Lvm.Bip.passIR4T_sem (bX := bX) hpL I cur i1 hL hn i3 i4 i5 i6
        have hDge : bX ≤ baseX4 bX L.length (p + 1) := by unfold baseX4; split_ifs <;> omega
        have hD64 : baseX4 bX L.length (p + 1) + L.length < 2 ^ 64 := by unfold baseX4; split_ifs <;> omega
        have hPLNext := hPassPL cur _ _ _ i1 hDge hD64 hL i3 i4 i5 i6 i7
        refine ⟨inv_decS j1 (by decide),
          by rw [size_decS, size_sem, i2], ?_, ?_, ?_, ?_, ?_⟩
        · rw [rd_decS (by decide), j2]
        · exact (rd_decS (by decide) _).trans (j3.trans (congrArg toWord (baseX4_two bX L.length p).symm))
        · exact (rd_decS (by decide) _).trans (j4.trans (by simp only [wseq]))
        · rw [rd_decS (by decide), j5]
        · rw [rd_decS (by simp only [rCP, regs] at hpR ⊢; omega), hPLNext]
    unfold sortIR4T
    rw [semXIR_seq]
    generalize semXIR I (sortPre4 bX pL) sW = sS at h0 hM0 hPL0 hz0
    obtain ⟨n0, w0, S0, D0, P0⟩ := h0
    have hE : ∀ i, i ≠ rCP → i ≠ cTmp → Lvm.X.rd (entryK rCP rNP 64 sS.M) i = Lvm.X.rd sS.M i :=
      fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have hME : Inv (entryK rCP rNP 64 sS.M) :=
      inv_of_frame hM0 (size_entryK ..) fun i hi => hE i (by simp only [rCP]; omega) (by simp only [cTmp]; omega)
    have hPI := hPI_gen ⟨entryK rCP rNP 64 sS.M, sS.o⟩ hME (by rw [size_entryK, hz0])
      (by rw [hE _ (by decide) (by decide), S0]; simp [baseX4])
      (by rw [hE _ (by decide) (by decide), D0]; rfl)
      (by rw [hE _ (by decide) (by decide), w0]; rfl)
      (by rw [hE _ (by decide) (by decide), n0])
      (by rw [hE _ (by simp only [rCP, regs] at hpR ⊢; omega) (by simp only [cTmp, regs] at hpR ⊢; omega), hPL0])
    simp only [semXIR, entryK64 hM0 P0]
    exact (hPI 64).2.2.2.2.2.2
  rw [idxIR4T,semXIR_seq]
  exact sortFrame _ hMW hWsz hWalkPL

end Lvm.Bip

end ScopePackedExtInitFrame

section ScopePackedRawWalk


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 320000
variable {c : Digest} {π : Proof} {L : Log}

theorem half_raw (r : Reader c π L) (s : St) (pos bit k : Nat) (h : Ready r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (hs : 64 ≤ L[k].1.size) :
    target (semXIR (crTape c π L) (half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32) := by
  let I := crTape c π L
  let a := XIR.blk [.const crHc (toWord (bit+1))]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crHc]) h.inv
  have rf (z : Nat) (hn : z ≠ crHc) : rd u.M z = rd s.M z := by
    simp [u,a,semXIR,runPrims,Prim.run,rd_set_ne,Ne.symm hn]
  have hc : rd u.M crHc = toWord (bit+1) := by
    have := h.inv.1
    simp only [u,a,semXIR,runPrims,List.foldl,Prim.run,rd_set_self
      (show crHc < s.M.size by unfold crHc regs at *; omega)]
  have addr := cr_child_sem I u hm hp hb ((rf crX (by decide)).trans hx)
    ((rf crP (by decide)).trans h.position) hc
  have ht := r.dom.posE_lt hk
  unfold half target
  rw [semXIR_seq,semXIR_seq,cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega)]
  rfl

attribute [local irreducible] fetch half

def prefixWalk (l : Layer) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d+1 => do
    let t ← l.prefixWalk pre p root (shift+1) d
    let e ← l.firstKey pre (l.leaf p / 2^(shift+1)) t
    return if l.leaf p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32

def prefixRow (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← l.prefixWalk pre p root 0 (l.leaf p).log2
  let e ← l.firstKey pre (l.leaf p) t
  return e.1.extract 0 256

theorem walk_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < l.count)
    (root : Digest) (shift d : Nat) (depth : shift+d = (l.leaf p).log2) :
    (l.prefixWalk (L.take r.cutoff) p root shift d = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.walk r.base r.slot shift d) s).M crOk = 0) ∨
    ∃ t : Digest, l.prefixWalk (L.take r.cutoff) p root shift d = some t ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      let u := semXIR (crTape c π L) (l.walk r.base r.slot shift d) s
      Ready r (l.leaf p) u ∧ target u = lanes t := by
  induction d generalizing shift with
  | zero =>
    right
    exact ⟨root,by rw [prefixWalk],fun s h ht => by rw [walk]; exact ⟨h,ht⟩⟩
  | succ d ih =>
    let I := crTape c π L
    let i := l.leaf p / 2^(shift+1)
    have hd : (l.leaf p).log2 < 64 := by
      rw [leaf_depth l p hp]; split <;> cases l <;> decide
    have hr := l.leaf_range p hp
    have big : 0 < l.leaf p := lt_of_lt_of_le (by cases l <;> decide) hr.1
    have size := (Nat.log2_eq_iff big.ne').mp rfl
    have div : 2^d ≤ i ∧ i < 2^(d+1) := by
      unfold i
      rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← pow_add,
        show d+(shift+1) = (l.leaf p).log2 by omega,show d+1+(shift+1) = (l.leaf p).log2+1 by omega]
      exact size
    have hi : 0 < i := lt_of_lt_of_le (by positivity) div.1
    have di : i.log2 = d := (Nat.log2_eq_iff hi.ne').mpr div
    have inner : i < l.count := by
      unfold i; rw [pow_succ,← Nat.div_div_eq_div_mul]
      have := Nat.div_le_self (l.leaf p) (2^shift)
      omega
    let a := l.walk r.base r.slot (shift+1) d
    let b := l.fetch (shift+1) (l.nodeTag (2^d)) 0 r.base r.slot
    have wa := (walk_static l r.base r.slot (shift+1) d 0).1
    have wb := (fetch_static l (shift+1) (l.nodeTag (2^d)) 0 r.base r.slot 0).1
    have keep (s : St) (hs : Inv s.M) :
        rd (semXIR I (l.walk r.base r.slot shift (d+1)) s).M crOk =
        rd (semXIR I b (semXIR I a s)).M crOk := by
      rw [walk,semXIR_seq,semXIR_seq]
      obtain ⟨wf,_,_,_,_,_,nw⟩ := half_static shift 0
      exact frame I _ _ wf (inv_sem I wb (inv_sem I wa hs)) _ (by decide) (nw _ (by simp))
    rcases ih (shift+1) (by omega) with ⟨lost,dead⟩|⟨t,prev,hit⟩
    · exact .inl ⟨by simp [prefixWalk,lost],fun s h ht => (keep s h.inv).trans
        (fetch_zero l I _ (inv_sem I wa h.inv) (dead s h ht) _ _ _ _ _)⟩
    rcases fetch_split l r p (shift+1) i hp (by omega) rfl t (l.nodeTag (2^d))
        (by rw [← di]; exact inner_tag l i hi inner) 0 (by rw [ite_eq_left inner]) with
      ⟨missing,absent⟩|⟨k,hk,key,len,found⟩
    · exact .inl ⟨by simp only [prefixWalk,prev,bind,Option.bind_some]; rw [show l.leaf p / 2^(shift+1) = i from rfl,missing]; rfl,fun s h ht => (keep s h.inv).trans (absent _ (hit s h ht).1 (hit s h ht).2)⟩
    right
    refine ⟨if l.leaf p / 2^shift % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32,?_,?_⟩
    · simp only [prefixWalk,prev,bind,Option.bind_some]; rw [show l.leaf p / 2^(shift+1) = i from rfl,key]; rfl
    intro s h ht
    obtain ⟨ready,hx,_⟩ := found _ (hit s h ht).1 (hit s h ht).2
    rw [ite_eq_left inner] at len
    have lim : l.count ≤ 6553600 := by cases l <;> decide
    dsimp only
    rw [walk,semXIR_seq,semXIR_seq]
    exact ⟨ready.half_frame I shift, half_raw r _ _ shift k ready (by omega) (by omega) hk hx (by omega)⟩

end Packed674.Layer

end ScopePackedRawWalk

section ScopePackedRawPath


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 320000
variable {c : Digest} {π : Proof} {L : Log}
attribute [local irreducible] walk fetch

structure Reads (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray) : Prop where
  range : p < l.count
  size : row.size = 256
  run : ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
    let u := semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s
    Ready r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length, ∃ suffix : ByteArray,
      L[k].1 = row ++ suffix ∧ rd u.M crX = toWord (posE4 r.start L k) ∧
        rd u.M crQn = toWord L[k].1.size

theorem reads_of_opened (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray)
    (op : l.Opened root (L.take r.cutoff) p row) (hc : l.Clear r root p) :
    l.Reads r root p row := by
  refine ⟨op.1,op.2.1,fun s h ht => ?_⟩
  obtain ⟨hu,k,hk,eq,hx,hn⟩ := path_sem l r p root hc row op s h ht
  exact ⟨hu,k,hk,_,eq,hx,hn⟩

theorem path_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < l.count)
    (root : Digest) :
    (l.prefixRow (L.take r.cutoff) root p = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s).M crOk = 0) ∨
    ∃ row, l.prefixRow (L.take r.cutoff) root p = some row ∧ l.Reads r root p row := by
  let I := crTape c π L
  have wf := (walk_static l r.base r.slot 0 (l.leaf p).log2 0).1
  rcases walk_split l r p hp root 0 (l.leaf p).log2 (by simp) with ⟨lost,dead⟩|⟨t,prev,hit⟩
  · left
    refine ⟨by simp [prefixRow,lost],?_⟩
    intro s h ht
    rw [path,semXIR_seq]
    exact fetch_zero l I _ (inv_sem I wf h.inv) (dead s h ht) _ _ _ _ _
  rcases fetch_split l r p 0 (l.leaf p) hp (by decide) (by simp) t _ (leaf_tag l p hp) 2
      (by rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)]) with ⟨missing,dead⟩|⟨k,hk,key,len,found⟩
  · left
    refine ⟨by simp [prefixRow,prev,missing],?_⟩
    intro s h ht
    rw [path,semXIR_seq]
    exact dead _ (hit s h ht).1 (hit s h ht).2
  rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)] at len
  have split : L[k].1.extract 0 256 ++ L[k].1.extract 256 L[k].1.size = L[k].1 := by
    rw [Lvm6.Inner4Ary.Node.extract_append_extract _ (by decide) (by omega) le_rfl,
      Lvm6.CompactB.ByteArray.extract_self]
  refine .inr ⟨L[k].1.extract 0 256,by simp [prefixRow,prev,key],hp,by rw [ByteArray.size_extract,len]; decide,?_⟩
  intro s h ht
  obtain ⟨hu,hx,hn⟩ := found _ (hit s h ht).1 (hit s h ht).2
  dsimp only
  rw [path,semXIR_seq]
  exact ⟨hu,k,hk,_,split.symm,hx,hn⟩

attribute [local irreducible] path copyRow

theorem read_row_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (root : Digest) (row : ByteArray)
    (op : l.Reads r root p row)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let depth := if p < l.deep then l.height else l.height-1
    let u := semXIR (crTape c π L) (l.readRow r.base r.slot depth) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  let a := l.path r.base r.slot (l.leaf p).log2
  obtain ⟨hr,k,hk,_,he,hx,hn⟩ := op.run s h ht
  obtain ⟨wf,lo,_,_,nw,_⟩ := path_static l r.base r.slot (l.leaf p).log2 0
  have hw' := (frame I a s wf h.inv crWA (by decide) nw).trans hw
  obtain ⟨hm,hwa,wds,fr⟩ := copy_sem r (semXIR I a s) hr.inv dst ha ha'
    (by rw [size_sem]; exact hsz) hw' k hk hx hn row _ he op.size
  dsimp only
  rw [← leaf_depth l p op.range,readRow,semXIR_seq,semXIR_ite,hr.ok,ite_eq_right (by decide)]
  exact ⟨hm,hwa,wds,fun y hy hout => (fr y hy hout).trans (hframeK I a s lo y hy)⟩

end Packed674.Layer

end ScopePackedRawPath
