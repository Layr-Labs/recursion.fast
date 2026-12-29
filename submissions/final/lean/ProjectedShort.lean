import ProjectedLedger
import ProjectedTranscript
import ProjectedTerminalWeights
import Lvm6WhirPos
import ProjectedParser
import ProjectedTapeWords

-- ProjectedSampling.lean
section
namespace Lvm6.ProjectedSampling
open ProjectedLedger ProjectedTranscript RecursionFast
open Lvm.FS (chalOf chalOf_injective)
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open Whir (e2Nat posE2 card_posE2)
open scoped NNReal ENNReal Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
noncomputable section
def width:Stage→ℕ | .outer => 22 | .middle => 21
def rows:Stage→ℕ | .outer => 5 | .middle => 3
def ticket:Stage→Ticket | .outer => .outerQueries | .middle => .middleQueries
theorem n_eq (a:Stage):a.n=2 ^ width a:=by cases a <;> rfl
theorem fit (a:Stage):a.draws=rows a * 5∧5 * width a≤128:=by
  cases a <;> decide +kernel
def slot (a:Stage) (i lo hi:ℕ):ℕ :=
  let j:=i * width a
  let v:=(if j/64=0 then lo else hi) >>> (j%64)
  let z:=if j%64 + width a > 64 then (v ||| (hi <<< (64-j%64))) % 2^64 else v
  z &&& (2^width a - 1)
abbrev Last:=Fin 8→Fin 256
abbrev High:=K × Last
def low (d:Digest):E2:=e2OfE (chalOf d)
def splitFirst:Digest ≃ E × Last :=
  Equiv.ofBijective (fun d => (chalOf d,fun i:Fin 8 => (d[24+i.val]'(by omega)).toFin))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨chalOf_injective,by
      simp [Last,Fintype.card_prod,BF64.card_ext3]⟩)
def split:Digest ≃ E2 × High :=
  (splitFirst.trans (Equiv.prodCongr eSplit (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
def splitMany (m:ℕ):(Fin m→Digest) ≃ (Fin m→E2) × (Fin m→High) :=
  (Equiv.piCongrRight fun _ => split).trans (Equiv.arrowProdEquivProdArrow _ _ _)
theorem split_low {m:ℕ} (v:(Fin m→E2) × (Fin m→High)) :
    (fun i => low ((splitMany m).symm v i))=v.1 :=
  congrArg Prod.fst ((splitMany m).apply_symm_apply v)
def pos (a:Stage) (v:Fin (rows a)→Digest) (i:Fin a.draws):Fin (2^width a) :=
  posE2 (width a) 5 (rows a) a.draws (by decide) (fit a).1.le (fun j => low (v j)) i
theorem slot_eq (a:Stage) (i lo hi:ℕ) (hi₅:i < 5) (hlo:lo < 2^64) :
    slot a i lo hi=(lo + 2^64 * hi) / (2^width a)^i % 2^width a:=by
  have h1:lo >>> 44 < 2^20:=by rw [Nat.shiftRight_eq_div_pow]; omega
  have h2:lo >>> 63 < 2^1:=by rw [Nat.shiftRight_eq_div_pow]; omega
  have h3:lo >>> 44 ||| hi <<< 20=hi <<< 20 + (lo >>> 44):=by
    rw [Nat.or_comm,Nat.shiftLeft_add_eq_or_of_lt h1]
  have h4:lo >>> 63 ||| hi <<< 1=hi <<< 1 + (lo >>> 63):=by
    rw [Nat.or_comm,Nat.shiftLeft_add_eq_or_of_lt h2]
  unfold slot
  rw [Nat.and_two_pow_sub_one_eq_mod]
  interval_cases i <;> cases a <;> norm_num [width] <;>
    (try rw [h3]) <;> (try rw [h4]) <;>
    (try simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]) <;> omega
theorem position_eq (a:Stage) (v:Fin (rows a)→Digest) (i:Fin a.draws) :
    let d:=v ⟨i.val / 5,(Nat.div_lt_iff_lt_mul (by decide:0 < 5)).mpr
      (i.isLt.trans_le (fit a).1.le)⟩
    (pos a v i).val=slot a (i.val % 5) (kToNat ((chalOf d).limb 0))
                       (kToNat ((chalOf d).limb 1)):=by
  dsimp only
  rw [slot_eq _ _ _ _ (Nat.mod_lt _ (by decide)) (kToNat_lt _)]
  rfl
def mass {α:Type} [Fintype α] (s:Finset α):ℝ≥0 :=
  s.card / (Fintype.card α:ℝ≥0)
theorem mass_prod {α β:Type} [Fintype α] [Fintype β] (s:Finset α) (t:Finset β) :
    mass (s ×ˢ t)=mass s * mass t:=by
  unfold mass
  rw [card_product,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]
theorem mass_univ {α:Type} [Fintype α] [Nonempty α] :
    mass (univ:Finset α)=1:=by
  unfold mass
  rw [card_univ,div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
theorem mass_low (m:ℕ) (P:(Fin m→E2)→Prop) [DecidablePred P] :
    mass (univ.filter fun v:Fin m→Digest => P (fun i => low (v i))) =
    mass (univ.filter P):=by
  have hm:(univ.filter fun v:Fin m→Digest => P (fun i => low (v i))).map
      (splitMany m).toEmbedding=(univ.filter P) ×ˢ univ:=by
    ext y
    simp only [mem_map_equiv,mem_filter,mem_univ,true_and,mem_product,
      and_true,split_low]
  trans mass ((univ.filter P) ×ˢ (univ:Finset (Fin m→High)))
  · rw [← hm]
    unfold mass
    rw [Finset.card_map,Fintype.card_congr (splitMany m)]
  · rw [mass_prod]
    rw [mass_univ,mul_one]
abbrev Site (a:Stage):=Fin (2 ^ width a)
abbrev Stream (a:Stage):=Fin (rows a)→Digest
def confined (a:Stage) (S:Finset (Site a)):Finset (Stream a) :=
  univ.filter fun v => ∀ k,pos a v k∈S
theorem mass_confined (a:Stage) (S:Finset (Site a)) :
    mass (confined a S)≤((S.card:ℝ≥0) / a.n)^a.draws:=by
  let P:=fun v:Fin (rows a)→E2 =>
    ∀ i,posE2 (width a) 5 (rows a) a.draws (by decide) (fit a).1.le v i∈S
  change mass (univ.filter fun v:Stream a => P (fun i => low (v i)))≤_
  let _:DecidablePred P:=fun v => by unfold P; infer_instance
  rw [mass_low _ P,n_eq]
  unfold mass
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      div_le_iff₀ (by rw [card_E2]; positivity),mul_comm,
      ← ENNReal.coe_le_coe,ENNReal.coe_mul,ENNReal.coe_pow,
      ENNReal.coe_pow,ENNReal.coe_div (by positivity)]
  simp only [ENNReal.coe_natCast]
  exact card_posE2 (by decide:0 < 5) (fit a).2 (fit a).1.le S
theorem sample_nn (a:Stage) :
    nn (raw (ticket a))=((a.late:ℝ≥0) / a.n)^a.draws:=by
  have he:raw (ticket a)=sample a:=by cases a <;> rfl
  rw [he,← NNReal.coe_inj]
  unfold nn sample
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  rfl
def accepted (a:Stage):Finset Digest :=
  univ.filter fun d => kToNat ((chalOf d).limb 0) < cutoff (ticket a)
theorem mass_accepted (a:Stage) :
    mass (accepted a)=(cutoff (ticket a):ℝ≥0) / 2^64:=by
  have hc:cutoff (ticket a)≤2^64:=(ticket_checked _).2.2.2.2.1.le
  unfold mass accepted
  rw [ProjectedTerminal.gate_card hc,fintype_card_digest]
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring
def address (a:Stage) (d:Digest) (i:Fin (rows a)) :=
  coinKey d (2^63 ||| i.val)
theorem address_eq {a:Stage} (d:Digest) (i:Fin (rows a)) :
    address a d i=coinKey d (2^63+i.val):=by
  have hi:=i.isLt.trans_le (show rows a≤2^63 by cases a <;> decide +kernel)
  rw [address,Nat.or_comm,Nat.or_two_pow_eq_add_of_lt hi,Nat.add_comm]
theorem address_inj {a:Stage} {d e:Digest} {i j:Fin (rows a)}
    (h:address a d i=address a e j):d=e∧i=j:=by
  rw [address_eq,address_eq] at h
  have hr:rows a≤2^32:=by cases a <;> decide +kernel
  have hx:=coin_inj (by omega) (by omega) h
  exact ⟨hx.1,Fin.ext (Nat.add_left_cancel hx.2)⟩
theorem address_kind {a:Stage} (d:Digest) (i:Fin (rows a)) :
    select (address a d i) = .coin .index:=by
  rw [address_eq]
  exact select_index d (i.isLt.trans_le (by cases a <;> decide +kernel))
theorem address_free {L:Log} {q:ByteArray} {d:Digest}
    (hd:d∉badAnswers L q) {a:Stage} (i:Fin (rows a)) :
    address a d i∉L.map Prod.fst:=by
  have hc : ¬ Bad (L ++ [(q,d)]):=fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩)
  intro hin
  obtain ⟨j,hj,he⟩:=List.getElem_of_mem hin
  rw [List.getElem_map,address_eq] at he
  have hj':j < L.length:=by simpa using hj
  have hf:=coin_before (i:=j) (j:=L.length) hc
     (by simp; omega) (by simp) (c:=2^63+i.val) (by
       rw [List.getElem_append_left hj',List.getElem_concat_length rfl]
       exact he)
  omega
theorem earlier_seed {L:Log} {q:ByteArray} {d:Digest}
    (hd:d∉badAnswers L q) {e:Digest} (he:e∈L.map Prod.snd) :
    e≠d:=by
  have hc : ¬ Bad (L ++ [(q,d)]):=fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hnd:((L ++ [(q,d)]).map Prod.snd).Nodup :=
    by by_contra hn; exact hc (.inr (.inl hn))
  rw [List.map_append,List.nodup_append] at hnd
  exact fun h => hnd.2.2 _ he _ (by simp) h
theorem mass_union {α:Type} [Fintype α] [DecidableEq α] (s t:Finset α) :
    mass (s∪t)≤mass s + mass t:=by
  unfold mass
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le s t) zero_le
theorem mass_mono {α:Type} [Fintype α] {s t:Finset α} (h:s ⊆ t):mass s≤mass t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) zero_le
def ticketBad (L:Log) (q:ByteArray) (a:Stage) (S:Finset (Site a)) :
    Finset (Digest × Stream a) :=
  (badAnswers L q ×ˢ univ)∪(accepted a ×ˢ confined a S)
theorem ticket_bound {L:Log} {d:Digest} {c:ℕ}
    (h : ¬Bad L) (hq:coinKey d c∉L.map Prod.fst) (hl:L.length < logCap)
    (a:Stage) (S:Finset (Site a)) (hs:S.card≤a.late) :
    mass (ticketBad L (coinKey d c) a S)≤nn (charge (.projected (ticket a))):=by
  have h₁:=budget h hq hl
  rw [fee_coin,Nat.cast_zero,mul_zero,add_zero] at h₁
  have h₂:=mass_confined a S
  have h₃:mass (confined a S)≤nn (raw (ticket a)):=by
    rw [sample_nn]
    exact h₂.trans (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) zero_le) _)
  unfold ticketBad
  refine (mass_union (badAnswers L (coinKey d c) ×ˢ (univ:Finset (Stream a)))
      (accepted a ×ˢ confined a S)).trans ?_
  rw [mass_prod,mass_univ,mul_one,mass_prod,mass_accepted]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₃ zero_le)).trans ?_
  rw [← NNReal.coe_le_coe]
  have hn:(0:ℝ)≤raw (ticket a):=by exact_mod_cast (ticket_checked _).1.le
  unfold nn
  push_cast
  rw [Real.coe_toNNReal _ hn]
  have hsum:0≤(charge (.projected (ticket a)):ℝ):=by
    simp only [charge,gated,ProjectedLedger.previous,limb]
    push_cast
    positivity
  rw [Real.coe_toNNReal _ hsum]
  simp only [charge,gated,ProjectedLedger.previous,limb,logCap]
  push_cast
  norm_num
  linarith
def word:Digest ≃ Fin (2^256) :=
  digestEquiv.trans (finFunctionFinEquiv.trans (finCongr (by decide:256^32=2^256)))
theorem bytes (d:Digest) :
    (word d).val = ∑ i:Fin 32,(digestEquiv d i).val * 256 ^ i.val:=rfl
def retain (b:ℕ) (d:Digest):Fin (2^b) :=
  ⟨(word d).val % 2^b,Nat.mod_lt _ (by positivity)⟩
def hits (b:ℕ) (F:Finset (Fin (2^b))):Finset Digest :=
  univ.filter fun d => retain b d∈F
theorem hits_card (b:ℕ) (hb:b≤256) (F:Finset (Fin (2^b))) :
    (hits b F).card=2^(256-b) * F.card:=by
  let p:Digest ≃ Fin (2^(256-b)) × Fin (2^b) :=
    word.trans ((finCongr (by rw [← pow_add,Nat.sub_add_cancel hb])).trans
      finProdFinEquiv.symm)
  have he:hits b F=(univ ×ˢ F).map p.symm.toEmbedding:=by
    ext d
    simp only [hits,mem_map_equiv,Equiv.symm_symm,mem_product,mem_univ,
      mem_filter,true_and]
    rfl
  rw [he,card_map,card_product,card_univ,Fintype.card_fin]
theorem hits_mass (b:ℕ) (hb:b≤256) (F:Finset (Fin (2^b))) :
    mass (hits b F)=(F.card:ℝ≥0) / 2^b:=by
  unfold mass
  rw [hits_card b hb,fintype_card_digest,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hb,mul_comm]
theorem hit_budget {b n:ℕ} (hb:b≤256) (F:Finset (Fin (2^b)))
    (hn:F.card≤n) (hn':n≤logCap) :
    mass (hits b F)≤(logCap:ℝ≥0) / 2^b:=by
  rw [hits_mass b hb]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hn.trans hn')) zero_le
theorem wide_budget (F:Finset (Fin (2^252))) (hf:F.card≤logCap) :
    mass (hits 252 F) + 24 / (2048 * 2^128)≤nn (charge .longLabel):=by
  apply (add_le_add_left (hit_budget (by decide) F hf le_rfl) _).trans
  rw [← NNReal.coe_le_coe]
  simp only [nn,charge,ProjectedLedger.previous,logCap]
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  norm_num
def c:ℝ:=5 / (2 * 2^120)
def scale:ℝ:=8192
def G (i:ℕ):ℝ:=(1 + (rho:ℝ))^i
def cost (i:ℕ) (x:ℝ):ℝ:=max 0 (x-G i) / (scale * G i)
def bonus (a:Stage) (g n:ℕ):ℝ:=max 0 ((factor a g:ℝ) / (1+c*n) - 1)
theorem excess (a:Stage) (g b:ℕ) (hp:(g,b)∈short a)
    (n:ℕ) (hn:n≤logCap) (F:Finset (Fin (2^b))) (hf:F.card≤n) :
    (mass (hits b F):ℝ) * bonus a g n≤8 / 2^120:=by
  have hb:=(of_decide_eq_true (List.all_eq_true.mp (widths_checked a) (g,b) hp)).2.2.1
  rw [hits_mass b (by omega)]
  push_cast
  have hc:0 < c:=by unfold c; norm_num
  have hn':(n:ℝ)≤2^120:=by unfold logCap at hn; exact_mod_cast hn
  have hupper:c*n≤5/2:=by unfold c; linarith
  have he:=short_excess a g b hp (c*n) (by positivity) hupper
  have hmul:c*n * bonus a g n≤20 * (price b:ℝ):=by
    unfold bonus
    rcases le_total ((factor a g:ℝ) / (1+c*n) - 1) 0 with hl | hl
    · rw [max_eq_left hl,mul_zero]
      unfold price
      positivity
    · rw [max_eq_right hl]
      exact he
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hf) (by positivity:(0:ℝ)≤2^b)) (le_max_left _ _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc]
  refine hmul.trans_eq ?_
  unfold price c
  push_cast
  ring
def loc (a:Stage) (g n:ℕ) (hit:Prop):ℝ :=
  if hit then factor a g else min (factor a g:ℝ) (1+c*n)
theorem c_pos:0 < c:=by unfold c; norm_num
theorem factor_ge (a:Stage) (g:ℕ):1≤(factor a g:ℝ):=by
  unfold factor
  push_cast
  exact one_le_pow₀ (by simpa only [le_add_iff_nonneg_right] using
    (show (0:ℝ)≤1 / (ramp a:ℝ) by positivity))
theorem loc_ge (a:Stage) (g n:ℕ) (old:Prop):1≤loc a g n old:=by
  have:=c_pos
  unfold loc
  split_ifs
  · exact factor_ge a g
  · exact le_min (factor_ge _ _) (by simp only [le_add_iff_nonneg_right]; positivity)
theorem loc_step (a:Stage) (g n:ℕ) (old fresh:Prop) :
    loc a g n old≤loc a g (n+1) (old∨fresh) ∧
    loc a g (n+1) (old∨fresh)≤loc a g n old * (1+c) *
      (1 + if fresh then bonus a g n else 0):=by
  have hc:=c_pos
  have hK:=factor_ge a g
  have h:1≤1 + (if fresh then bonus a g n else 0):=by
    split_ifs
    · exact le_add_of_nonneg_right (le_max_left _ _)
    · simp
  have hm:loc a g n old≤loc a g n old * (1+c) *
      (1 + if fresh then bonus a g n else 0):=by
    have hg:=loc_ge a g n old
    exact (le_mul_of_one_le_right (by linarith) (by linarith:1≤1+c)).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) h)
  by_cases ho:old
  · have hq:loc a g (n+1) (old∨fresh)=loc a g n old:=by simp [loc,ho]
    exact ⟨hq.ge,hq.le.trans hm⟩
  by_cases hf:fresh
  · have hu:loc a g (n+1) (old∨fresh)=(factor a g:ℝ):=by simp [loc,hf]
    rw [hu]
    refine ⟨by simp [loc,ho],?_⟩
    rcases le_total (factor a g:ℝ) (1+c*n) with hk | hk
    · exact (show (factor a g:ℝ)=loc a g n old by simp [loc,ho,hk]).le.trans hm
    · have ht:0 < 1+c*n:=by positivity
      have h':(factor a g:ℝ) / (1+c*n)≤1 + bonus a g n:=by
        unfold bonus
        linarith only [le_max_right 0 ((factor a g:ℝ)/(1+c*n)-1)]
      rw [div_le_iff₀ ht,mul_comm] at h'
      simp only [loc,ho,ite_false,min_eq_right hk,hf,ite_true]
      exact h'.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ht.le (by linarith)) (by unfold bonus; positivity))
  · simp only [loc,ho,hf,or_self,ite_false,Nat.cast_add,Nat.cast_one,add_zero,mul_one]
    refine ⟨min_le_min le_rfl (by linarith),?_⟩
    rcases le_total (factor a g:ℝ) (1+c*n) with hk | hk
    · rw [min_eq_left hk]
      exact (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) (by linarith))
    · rw [min_eq_right hk]
      exact (min_le_right _ _).trans
        (by nlinarith only [mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α:=ℝ) n)])
def total:ℝ:=Fintype.card Digest
theorem total_pos:0 < total:=by unfold total; rw [fintype_card_digest]; positivity
def mean (y:Digest→ℝ):ℝ:=(∑ d,y d) / total
theorem mean_bonus (a:Stage) (g b:ℕ) (hp:(g,b)∈short a)
    (n:ℕ) (hn:n≤logCap) (F:Finset (Fin (2^b))) (hf:F.card≤n) :
    mean (fun d => 1 + if d∈hits b F then bonus a g n else 0)≤1 + 8/2^120:=by
  have h:=excess a g b hp n hn F hf
  unfold mass at h
  push_cast at h
  unfold mean
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,add_div]
  change total / total + _≤_
  rw [div_self total_pos.ne',← div_mul_eq_mul_div]
  exact add_le_add_right h _
theorem mean_step (a:Stage) (g b:ℕ) (hp:(g,b)∈short a)
    (n:ℕ) (hn:n≤logCap) (F:Finset (Fin (2^b))) (hf:F.card≤n)
    (x:ℝ) (hx:0≤x) (y:Digest→ℝ)
    (h : ∀ d,y d≤x*(1+c)^3*(1+if d∈hits b F then bonus a g n else 0)) :
    mean y≤(1 + (rho:ℝ)) * x:=by
  have hc:=c_pos
  have hu:(1 + 8/(2:ℝ)^120)*(1+c)^3≤1 + (rho:ℝ):=by
    have ht:=Rat.cast_le (K:=ℝ) |>.mpr growth_checked.1
    unfold logCap at ht
    unfold c
    push_cast at ht
    norm_num at ht ⊢
    exact ht
  calc
    mean y≤x*(1+c)^3 * mean (fun d => 1 + if d∈hits b F then bonus a g n else 0):=by
      unfold mean
      rw [← mul_div_assoc,mul_sum]
      exact div_le_div_of_nonneg_right (sum_le_sum (fun d _ => h d)) total_pos.le
    _≤x*(1+c)^3 * (1+8/2^120):=mul_le_mul_of_nonneg_left
      (mean_bonus a g b hp n hn F hf) (by positivity)
    _=(1+8/2^120)*(1+c)^3 * x:=by ring
    _≤_:=mul_le_mul_of_nonneg_right hu hx
theorem rho_pos:(0:ℝ) < rho:=by unfold rho; positivity
theorem g_pos (i:ℕ):0 < G i:=by
  unfold G
  have:=rho_pos
  positivity
theorem g_succ (i:ℕ):G (i+1)=(1+(rho:ℝ))*G i:=pow_succ' _ _
theorem drift_step (i:ℕ) (x:ℝ) (y:Digest→ℝ)
    (hm : ∀ d,x≤y d) (h:mean y≤(1+(rho:ℝ))*x) :
    mean (fun d => cost (i+1) (y d))≤cost i x + 1000 / (2048 * 2^128):=by
  have hr:=rho_pos
  have hg:=g_pos i
  have hg':=g_pos (i+1)
  have hscale:0 < scale:=by unfold scale; norm_num
  have ht:=total_pos
  have ht0:0 < (Fintype.card Digest:ℝ):=ht
  have hgi:G i≤G (i+1):=by rw [g_succ]; nlinarith
  let w:=max 0 (x - G i)
  have hw:x≤w + G i:=by unfold w; linarith only [le_max_right 0 (x - G i)]
  have hl:mean (fun d => max 0 (y d - G (i+1)))≤mean y - x + w:=by
    have hl' : ∀ d,max 0 (y d - G (i+1))≤y d - x + w:=by
      intro d
      apply max_le
      · have hw':0≤w:=le_max_left _ _
        linarith only [hw',hm d]
      · linarith only [hw,hgi]
    unfold mean
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun d _ => hl' d)) ht.le).trans_eq ?_
    rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,
        nsmul_eq_mul,add_div,sub_div]
    unfold total
    rw [mul_div_cancel_left₀ _ ht0.ne',mul_div_cancel_left₀ _ ht0.ne']
  have hu:mean (fun d => max 0 (y d - G (i+1))) ≤
      (1+(rho:ℝ))*w + (rho:ℝ)*G (i+1):=by
    linarith only [hl,h,mul_le_mul_of_nonneg_left hw hr.le,
      mul_le_mul_of_nonneg_left hgi hr.le]
  have he:(rho:ℝ)/scale=1000 / (2048 * 2^128):=by
    unfold rho scale
    norm_num
  rw [← he]
  have hc:mean (fun d => cost (i+1) (y d)) =
      mean (fun d => max 0 (y d - G (i+1))) / (scale * G (i+1)):=by
    unfold mean cost
    rw [← sum_div,div_right_comm]
  rw [hc,div_le_iff₀ (mul_pos hscale hg')]
  refine hu.trans_eq ?_
  change _=(w / (scale * G i) + _) * _
  rw [add_mul (w / _),← mul_assoc ((rho:ℝ)/scale),div_mul_cancel₀ _ hscale.ne',
    g_succ,mul_left_comm scale,mul_left_comm (w / _),
    div_mul_cancel₀ _ (mul_pos hscale hg).ne']
theorem short_charge (i:ℕ) (a:Stage) (g b:ℕ) (hp:(g,b)∈short a)
    (n:ℕ) (hn:n≤logCap) (F:Finset (Fin (2^b))) (hf:F.card≤n)
    (x:ℝ) (hx:0≤x) (y:Digest→ℝ)
    (hm : ∀ d,x≤y d)
    (h : ∀ d,y d≤x*(1+c)^3*(1+if d∈hits b F then bonus a g n else 0)) :
    mean (fun d => cost (i+1) (y d)) + 24/(2048 * 2^128) ≤
       cost i x + (charge .shortLabel:ℝ):=by
  have ht:=drift_step i x y hm (mean_step a g b hp n hn F hf x hx y h)
  unfold charge rho ProjectedLedger.previous logCap
  push_cast
  norm_num at ht ⊢
  linarith only [ht]
theorem quiet (i:ℕ) (x y:ℝ) (h:y≤(1+(rho:ℝ))*x) :
    cost (i+1) y≤cost i x:=by
  have hg:=g_pos i
  have hr:=rho_pos
  have h₁:max 0 (y-G (i+1))≤(1+(rho:ℝ)) * max 0 (x-G i):=by
    rw [g_succ]
    apply max_le
    · exact mul_nonneg (by positivity) (le_max_left _ _)
    · linarith only [h,mul_le_mul_of_nonneg_left (le_max_right 0 (x-G i))
        (by positivity:0≤1+(rho:ℝ))]
  unfold cost
  refine (div_le_div_of_nonneg_right h₁ (mul_nonneg (by unfold scale; positivity)
    (g_pos _).le)).trans_eq ?_
  rw [g_succ,mul_left_comm scale,mul_div_mul_left _ _ (by positivity)]
theorem before_crossing (i:ℕ) (hi:i≤logCap) (x:ℝ) (hc:cost i x < 1) :
    x < 2^59:=by
  have ht:=Rat.cast_lt (K:=ℝ) |>.mpr (horizon_bound i hi)
  push_cast at ht
  change 8193 * G i < 2^59 at ht
  unfold cost scale at hc
  rw [div_lt_iff₀ (mul_pos (by norm_num) (g_pos i))] at hc
  linarith only [ht,hc,le_max_right 0 (x-G i)]
theorem drift_bound (a:Stage) (i:ℕ) (hi:i≤logCap)
    (x:ℝ) (hc:cost i x < 1) (Δ:ℕ) (hp:(factor a Δ:ℝ)≤x) :
    Δ < a.drift:=by
  have h:=before_crossing i hi x hc
  have hd:2^59≤factor a a.drift:=by
    cases a <;> decide +kernel
  have hd':=(Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at hd'
  by_contra! hu
  have hi':(factor a a.drift:ℝ)≤factor a Δ:=by
    unfold factor
    push_cast
    apply pow_le_pow_right₀ _ hu
    exact le_add_of_nonneg_right (by positivity)
  exact (not_le_of_gt h) (hd'.trans (hi'.trans hp))
theorem prior_coverage (a:Stage) (i:ℕ) (hi:i≤logCap)
    (x:ℝ) (hc:cost i x < 1) (S D:Finset (Site a))
    (hs:S.card < a.threshold) (hp:(factor a D.card:ℝ)≤x) :
    (S∪D).card≤a.late:=by
  have hd:=drift_bound a i hi x hc D.card hp
  have hu:=card_union_le S D
  have ht:=a.threshold_le
  unfold Stage.late
  omega
theorem mass_split {α β γ:Type} [Fintype α] [Fintype β] [Fintype γ]
    (e:β ≃ α × γ) (B:Finset β) (f:α→Finset γ)
    (h : ∀ a z,e.symm (a,z)∈B↔z∈f a) :
    mass B=(∑ a,mass (f a)) / Fintype.card α:=by
  have hc:B.card = ∑ a,(f a).card:=by
    calc
      B.card = ∑ p:α × γ,if e.symm p∈B then 1 else 0:=by
        rw [e.symm.sum_comp (fun x => if x∈B then (1:ℕ) else 0)]
        simp
      _=_:=by
        rw [Fintype.sum_prod_type]
        simp only [h]
        simp
  unfold mass
  rw [hc,Nat.cast_sum,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,
    ← sum_div,div_div,mul_comm]
theorem mass_biUnion {α β:Type} [Fintype β] [DecidableEq β] (I:Finset α)
    (f:α→Finset β) (p:ℝ≥0) (h : ∀ i,mass (f i)≤p) :
    mass (I.biUnion f)≤I.card * p:=by
  calc
    _ ≤ ∑ i∈I,mass (f i):=by
      unfold mass
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) zero_le
    _ ≤ ∑ _i∈I,p:=sum_le_sum (fun i _ => h i)
    _=_:=by rw [sum_const,nsmul_eq_mul]
def oneBlock (a:Stage) (S:Finset (Site a)) (blocks:Site a→Finset (Site a)) :=
  univ.biUnion fun i => confined a (S∪blocks i)
theorem block_mass (a:Stage) (S:Finset (Site a)) (blocks:Site a→Finset (Site a))
    (hs:S.card≤a.late) (hb : ∀ i,(blocks i).card≤span a) :
    mass (oneBlock a S blocks) ≤
      (a.n:ℝ≥0) * ((((a.late + span a:ℕ):ℝ≥0) / a.n)^a.draws):=by
  have he:a.n=(univ:Finset (Site a)).card:=by
    rw [card_univ,Fintype.card_fin,n_eq]
  conv_rhs => lhs; rw [he]
  apply mass_biUnion
  intro i
  apply (mass_confined a _).trans
  exact pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add hs (hb i)))) zero_le) _
structure Aim (a:Stage) where
  b:ℕ
  lower:bits a≤b
  upper:b≤256
  F:Finset (Fin (2^b))
  one:F.card≤1
def per (a:Stage):ℝ≥0:=1/2^(bits a)
theorem per_bound {a:Stage} (A:Aim a):mass (hits A.b A.F)≤per a:=by
  rw [hits_mass _ A.upper]
  exact (div_le_div_of_nonneg_right (show (A.F.card:ℝ≥0)≤1 by exact_mod_cast A.one)
    (by positivity:(0:ℝ≥0)≤2^A.b)).trans
      (div_le_div_of_nonneg_left zero_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) A.lower))
inductive Future (a:Stage):ℕ→Type
  | done:Future a 0
  | next {n:ℕ} (A:Aim a) (rest:Digest→Future a n):Future a (n+1)
def times {a:Stage}:{n:ℕ}→Future a n→(Fin n→Digest)→ℕ
  | _,.done,_ => 0
  | _,.next A rest,v =>
    (if v 0∈hits A.b A.F then 1 else 0) + times (rest (v 0)) (Fin.tail v)
def atLeast {a:Stage} {n:ℕ} (z:Future a n) (k:ℕ):Finset (Fin n→Digest) :=
  univ.filter fun v => k≤times z v
theorem first_draw {a:Stage} {n:ℕ} (A:Aim a) (rest:Digest→Future a n) (k:ℕ) :
    mass (atLeast (.next A rest) (k+1)) =
      (∑ d,mass (atLeast (rest d) (if d∈hits A.b A.F then k else k+1))) /
          Fintype.card Digest:=by
  apply mass_split (Fin.consEquiv (fun _:Fin (n+1) => Digest)).symm
  intro d v
  rw [atLeast,mem_filter,atLeast,mem_filter]
  simp only [mem_univ,true_and,times,Equiv.symm_symm,Fin.consEquiv,
    Equiv.coe_fn_mk,Fin.cons_zero,Fin.tail_cons]
  split_ifs <;> omega
theorem avg_spike {α:Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (p:α→ℝ≥0) (S:Finset α) (x y:ℝ≥0)
    (h : ∀ d,p d≤x + if d∈S then y else 0) :
    (∑ d,p d) / Fintype.card α≤x + mass S * y:=by
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun d _ => h d)) zero_le).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_mem,univ_inter,
      sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),← div_mul_eq_mul_div]
  rfl
theorem adaptive {a:Stage} {n:ℕ} (z:Future a n) :
    mass (atLeast z 1)≤n * per a∧mass (atLeast z 2)≤(n * per a)^2:=by
  induction z with
  | done =>
    have he (k:ℕ) (hk:0 < k):atLeast (.done:Future a 0) k = ∅ := by
      ext v
      rw [atLeast,mem_filter]
      simp [times,hk.ne']
    rw [he 1 (by decide),he 2 (by decide)]
    simp only [mass,card_empty,Nat.cast_zero,zero_div,zero_mul,zero_pow (by decide:2≠0)]
    exact ⟨le_rfl,le_rfl⟩
  | @next n A rest ih =>
    constructor
    · rw [first_draw A rest 0]
      refine (avg_spike _ (hits A.b A.F) (n * per a) 1 ?_).trans ?_
      · intro d
        by_cases hd:d∈hits A.b A.F
        · simp only [hd,ite_true]
          refine le_add_left ((mass_mono (subset_univ _)).trans_eq mass_univ)
        · simp only [hd,ite_false,add_zero]
          exact (ih d).1
      · rw [mul_one,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add_right (per_bound A) _
    · rw [first_draw A rest 1]
      refine (avg_spike _ (hits A.b A.F) ((n * per a)^2) (n * per a) ?_).trans ?_
      · intro d
        by_cases hd:d∈hits A.b A.F
        · simp only [hd,ite_true]
          exact le_add_left (ih d).1
        · simp only [hd,ite_false,add_zero]
          exact (ih d).2
      · refine (add_le_add_right (mul_le_mul_of_nonneg_right (per_bound A) zero_le) _).trans ?_
        rw [Nat.cast_succ]
        calc
          _=((n:ℝ≥0)+1)*n*(per a)^2:=by ring
          _≤((n:ℝ≥0)+1)*((n:ℝ≥0)+1)*(per a)^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le_self_add zero_le) zero_le
          _=_:=by ring
def futureBad {a:Stage} {n:ℕ} (S:Finset (Site a))
    (blocks:Site a→Finset (Site a)) (z:Stream a→Future a n) :
    Finset (Stream a × (Fin n→Digest)) :=
  univ.filter fun p => 2≤times (z p.1) p.2 ∨
    (p.1∈oneBlock a S blocks∧1≤times (z p.1) p.2)
theorem future_mass {a:Stage} {n:ℕ} (hn:n≤logCap) (S:Finset (Site a))
    (blocks:Site a→Finset (Site a)) (z:Stream a→Future a n)
    (hs:S.card≤a.late) (hb : ∀ i,(blocks i).card≤span a) :
    mass (futureBad S blocks z)≤1/2^153:=by
  let P:=(logCap:ℝ≥0) * per a
  have hh:(n:ℝ≥0) * per a≤P:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) zero_le
  have he:mass (futureBad S blocks z) =
       (∑ v,mass (atLeast (z v) (if v∈oneBlock a S blocks then 1 else 2))) /
           Fintype.card (Stream a):=by
    apply mass_split (Equiv.refl _)
    intro v w
    rw [futureBad,mem_filter,atLeast,mem_filter]
    simp only [mem_univ,true_and,Equiv.refl_symm,Equiv.refl_apply]
    by_cases h:v∈oneBlock a S blocks
    · simp only [h,ite_true,true_and]; omega
    · simp only [h,ite_false,false_and,or_false]
  rw [he]
  refine (avg_spike _ (oneBlock a S blocks) (P^2) P ?_).trans ?_
  · intro v
    split_ifs
    · exact le_add_left ((adaptive (z v)).1.trans hh)
    · rw [add_zero]
      exact (adaptive (z v)).2.trans (pow_le_pow_left₀ zero_le hh _)
  · refine (add_le_add_right (mul_le_mul_of_nonneg_right
        (block_mass a S blocks hs hb) zero_le) _).trans ?_
    have h:=Rat.cast_le (K:=ℝ) |>.mpr ((future_checked a).1.trans (future_checked a).2)
    rw [← NNReal.coe_le_coe]
    unfold P per
    unfold hit inBlock at h
    push_cast at h ⊢
    rw [mul_one_div]
    convert h using 1
    ring
theorem future_mem {a:Stage} {n:ℕ} (S:Finset (Site a))
    (blocks:Site a→Finset (Site a)) (z:Stream a→Future a n)
    (v:Stream a) (t:Fin n→Digest)
    (h:2≤times (z v) t ∨ ∃ j,1≤times (z v) t ∧
      ∀ i,pos a v i∉S→pos a v i∈blocks j) :
    (v,t)∈futureBad S blocks z:=by
  rw [futureBad,mem_filter]
  refine ⟨mem_univ _,?_⟩
  rcases h with h|⟨j,hj,hc⟩
  · exact Or.inl h
  · refine Or.inr ⟨mem_biUnion.mpr ⟨j,mem_univ _,?_⟩,hj⟩
    refine mem_filter.mpr ⟨mem_univ _,fun i => mem_union.mpr ?_⟩
    exact or_iff_not_imp_left.mpr (hc i)
def lateBad {a:Stage} {n:ℕ} (L:Log) (q:ByteArray) (S:Finset (Site a))
    (blocks:Site a→Finset (Site a)) (z:Digest→Stream a→Future a n) :
    Finset ((Digest × Stream a) × (Fin n→Digest)) :=
  (ticketBad L q a S ×ˢ univ) ∪
    (univ.filter fun p => (p.1.2,p.2)∈futureBad S blocks (z p.1.1))
theorem late_budget {a:Stage} {n:ℕ} {L:Log} {d:Digest} {ctr:ℕ}
    (h : ¬Bad L) (hq:coinKey d ctr∉L.map Prod.fst) (hl:L.length < logCap)
    (hn:n≤logCap) (S D:Finset (Site a)) (blocks:Site a→Finset (Site a))
    (z:Digest→Stream a→Future a n) (hb : ∀ i,(blocks i).card≤span a)
    (hs:S.card < a.threshold) (x:ℝ) (hc:cost L.length x < 1)
    (hp:(factor a D.card:ℝ)≤x) :
    mass (lateBad L (coinKey d ctr) (S∪D) blocks z) ≤
      nn (charge (.projected (ticket a))) + 1/2^153:=by
  have hf:=prior_coverage a L.length hl.le x hc S D hs hp
  let E:=univ.filter fun p:(Digest × Stream a) × (Fin n→Digest) =>
    (p.1.2,p.2)∈futureBad (S∪D) blocks (z p.1.1)
  refine (mass_union (ticketBad L (coinKey d ctr) a (S∪D) ×ˢ
    (univ:Finset (Fin n→Digest))) E).trans ?_
  rw [mass_prod,mass_univ,mul_one]
  refine add_le_add (ticket_bound h hq hl a _ hf) ?_
  rw [mass_split (Equiv.prodAssoc _ _ _) E (fun d' =>
    futureBad (S∪D) blocks (z d')) (by intro d' p; simp [E])]
  have hg:0 < (Fintype.card Digest:ℝ≥0):=Nat.cast_pos.mpr Fintype.card_pos
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun d' _ =>
    future_mass hn (S∪D) blocks (z d') hf hb)) zero_le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hg.ne']
theorem covers {ι:Type} (a:Stage) (J:Finset ι)
    (leaves:ι→Finset (Site a)) (g:ι→ℕ) (hg : ∀ j∈J,(leaves j).card≤g j)
    (x:ℝ) (hx:(∏ j∈J,(factor a (g j):ℝ))≤x) :
    (factor a (J.biUnion leaves).card:ℝ)≤x:=by
  refine le_trans ?_ hx
  unfold factor
  push_cast
  rw [prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
  exact card_biUnion_le.trans (sum_le_sum hg)
end
end Lvm6.ProjectedSampling
end

-- ProjectedShort.lean
section
namespace Lvm6.ProjectedShort
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedParser
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open Lvm.FS (chalOf kOfBytes)
open Multiproof.TruncatedMerkle (ofLE_split)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem le_take (l:List UInt8) : ∀ n,ofLE (l.take n) =
    ∑ i∈Finset.range n,(l.getD i 0).toNat * 256 ^ i:=by
  induction l with
  | nil => intro n; simp [ofLE]
  | cons a r ih =>
    intro n
    cases n with
    | zero => simp [ofLE]
    | succ n =>
      rw [List.take_succ_cons,sum_range_succ',ofLE,List.foldr_cons,← ofLE,ih n,mul_sum]
      simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,mul_one,pow_succ]
      rw [add_comm]
      congr 1
      exact sum_congr rfl fun i _ => by ring
theorem limb_le (xs:List UInt8) :
    kToNat (kOfBytes xs)=ofLE (xs.take 8):=by
  rw [le_take,← Fin.sum_univ_eq_sum_range (fun i => (xs.getD i 0).toNat * 256 ^ i)]
  rfl
theorem gate_eq (d:Digest):low64 d=kToNat ((chalOf d).limb 0) :=
  (limb_le d.toList).symm
theorem row_eq (d:Digest) :
    ofLE (d.toList.take 16)=Whir.e2Nat (low d):=by
  rw [ofLE_split _ 8 (by simp)]
  change _=kToNat (kOfBytes d.toList) + 2^64 * kToNat (kOfBytes (d.toList.drop 8))
  rw [limb_le,limb_le,List.take_take,List.drop_take]
  rfl
theorem index_eq (a:Stage) (d:Digest) (i:ℕ) :
    indexAt a d i=Whir.e2Nat (low d) / (2^width a)^i % (2^width a):=by
  rw [indexAt,row_eq,show height a=width a by cases a <;> rfl]
def draw (a:Stage) (H:ByteArray→Digest) (d:Digest):Stream a :=
  fun i => H (address a d i)
theorem at_index (a:Stage) (H:ByteArray→Digest) (d:Digest) (i:Fin a.draws) :
    (pos a (draw a H d) i).val =
      indexAt a (H (coinKey d (2^63 + i.val/5))) (i.val%5):=by
  rw [index_eq]
  have hi:=(Nat.div_lt_iff_lt_mul (by decide:0 < 5)).mpr (i.isLt.trans_le (fit a).1.le)
  rw [← address_eq d (⟨i.val/5,hi⟩:Fin (rows a))]
  rfl
theorem query_eq (a:Stage):queryTicket a=ticket a:=by cases a <;> rfl
theorem checked_rows {H:ByteArray→Digest} {pub:Public} {a:Stage} {n:ℕ}
    {r r':CompactB.Reader} {d:Digest} {e:Event}
    (h:(parseTicket pub (queryTicket a) n r d).run H=some (e,r')) :
    e.draw∈accepted a∧e.extensions=(keys (queryTicket a) e.draw).map H ∧
    e.draw=H (coinKey e.seed e.nonce)∧e.nonce < 2^32:=by
  obtain ⟨_,_,_,_,hn,_,hd,hc,hx,_⟩:=parseTicket_spec h
  rw [query_eq,gate_eq] at hc
  exact ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hx,hd,hn⟩
theorem queried {a:Stage} {H:ByteArray→Digest} {e:Event}
    (he:e.extensions=(keys (queryTicket a) e.draw).map H) (i:Fin a.draws) :
    (pos a (draw a H e.draw) i).val∈sortedUnique (positions a e.extensions):=by
  rw [at_index,he]
  simp only [sortedUnique,List.mem_eraseDups,List.mem_mergeSort,positions,List.mem_flatMap,
    List.mem_map,keys,List.mem_range]
  refine ⟨_,⟨_,⟨i.val/5,?_,rfl⟩,rfl⟩,i.val%5,Nat.mod_lt _ (by decide),by cases a <;> rfl⟩
  rw [Nat.div_lt_iff_lt_mul (by decide:0 < 5),(tree_spec a).2.2.1]
  exact i.isLt
theorem word_le (d:Digest):(word d).val=ofLE d.toList:=by
  have he:=le_take d.toList 32
  rw [List.take_of_length_le (by simp),← Fin.sum_univ_eq_sum_range] at he
  rw [he,bytes]
  apply sum_congr rfl
  intro i _
  have hd:d.toList.getD i.val 0=d[i.val]:=by
    simp [List.getD_eq_getElem?_getD]
  rw [hd]
  rfl
theorem byte_bit (d:Digest) (i:ℕ) (hi:i < 32) (j:ℕ) (hj:j < 8) :
    (word d).val.testBit (j+8*i)=d[i].toNat.testBit j:=by
  have hd:d.toList.getD i 0=d[i]:=by simp [List.getD_eq_getElem?_getD,hi]
  rw [word_le,← hd,← ofLE_div_mod,show 256=(2:ℕ)^8 by decide,
    Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,← pow_mul,Nat.testBit_div_two_pow]
theorem trim_retain {b:ℕ} (hb:b≤256) (d:Digest) :
    retain b (trim b d)=retain b d:=by
  apply Fin.ext
  change (word _).val % 2^b=(word _).val % 2^b
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases hi:i < b
  · have hd:i / 8 < 32:=by omega
    have hm:i % 8 < 8:=by omega
    rw [decide_eq_true hi,Bool.true_and,Bool.true_and]
    conv_lhs => arg 2; rw [← Nat.mod_add_div i 8]
    conv_rhs => arg 2; rw [← Nat.mod_add_div i 8]
    rw [byte_bit _ _ hd _ hm,byte_bit _ _ hd _ hm,trim,Vector.getElem_ofFn]
    by_cases h:(i/8+1)*8≤b
    · rw [ite_eq_left h]
    · simp only [h,show ¬b≤ i/8*8 by omega,ite_false,UInt8.toNat_ofNat']
      rw [Nat.testBit_mod_two_pow,
        Nat.testBit_mod_two_pow,decide_eq_true hm,decide_eq_true (by omega:i%8 < b-i/8*8)]
      rfl
  · simp [hi]
structure Loc where
  stage:Stage
  depth:ℕ
  idx:ℕ
def Loc.valid (l:Loc):Prop :=
  l.depth≤height l.stage∧l.idx < 2^l.depth
def Loc.hdr (l:Loc):ℕ :=
  (if l.depth=height l.stage then 0x6c65616600000000 else 0x6e6f646500000000)
    + level l.stage * 2^29 + l.depth * 2^23 + l.idx
theorem dimensions {l:Loc} (h:l.valid):l.depth≤22∧l.idx < 2^22:=by
  have hu:=h.1.trans (show height l.stage≤22 by cases l.stage <;> decide)
  exact ⟨hu,h.2.trans_le (Nat.pow_le_pow_right (by decide) hu)⟩
theorem header_lt (l:Loc) (hl:l.valid):l.hdr < 2^64:=by
  obtain ⟨hd,hj⟩:=dimensions hl
  have h:level l.stage≤1:=by cases l.stage <;> decide
  unfold Loc.hdr
  split <;> omega
theorem header_inj {l l':Loc} (hl:l.valid) (hl':l'.valid) (he:l.hdr=l'.hdr) :
    l=l':=by
  have h:=dimensions hl
  have h':=dimensions hl'
  rcases l with ⟨a,d,i⟩
  rcases l' with ⟨b,e,j⟩
  simp only [Loc.hdr] at he
  simp only at h h'
  by_cases hd:d=height a <;> by_cases hj:e=height b <;>
    simp only [hd,hj,ite_true,ite_false] at he <;>
    cases a <;> cases b <;> simp only [ProjectedParser.level,height] at he hd hj <;>
    simp [Loc.mk.injEq] <;> omega
def parse (q:ByteArray):Option Loc :=
  if h : ∃ l:Loc,l.valid∧(select q = .leaf∨select q = .node)∧wordAt q 0=l.hdr then some (Classical.choose h) else none
theorem parse_iff (q:ByteArray) (l:Loc) :
    parse q=some l↔l.valid∧(select q = .leaf∨select q = .node)∧wordAt q 0=l.hdr:=by
  unfold parse
  split
  · rename_i h
    have hc:=Classical.choose_spec h
    refine ⟨fun he => Option.some.inj he ▸ hc,?_⟩
    intro he
    exact congrArg some (header_inj hc.1 he.1 (hc.2.2.symm.trans he.2.2))
  · rename_i h
    exact iff_of_false (by simp) (fun he => h ⟨l,he⟩)
end
end Lvm6.ProjectedShort
end
