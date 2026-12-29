import ProjectedFrontBridge
import ProjectedPending
import ProjectedSetupCharge

-- ProjectedFrontChain.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast ProjectedTranscript ProjectedSampling ProjectedParser
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
attribute [local irreducible] Fintype.card Finset.univ
namespace Serial
variable {P T L:Log} {q:ByteArray} {d:Digest}
theorem key_eq (d:Digest):Chain.key d=rustKey d []:=by
  simp [rustKey,Chain.key,Lvm.FS.toQ]
  rfl
theorem role (d:Digest):select (Chain.key d) = .chain:=by
  rw [key_eq]
  exact rust_roles d (.inr (.inr (.inl rfl)))
theorem fresh (hp : ¬Bad (P ++ [(q,d)])) :
    Chain.key d∉(P ++ [(q,d)]).map Prod.fst:=by
  intro h
  obtain ⟨e,he,hq⟩:=List.mem_map.mp h
  obtain ⟨i,hi,hz⟩:=List.getElem_of_mem he
  have hb:P.length < (P ++ [(q,d)]).length:=by simp
  have ha:(P ++ [(q,d)])[P.length].2=d:=by simp
  have hi':=rust_before hp hi hb (p:=[]) (by rw [ha,hz,hq,key_eq])
  simp only [List.length_append,List.length_singleton] at hi
  omega
theorem run {n:ℕ} (hp : ¬Bad (P ++ (q,d)::T))
    (t:Answers n) (hr:Chain.follow (P ++ (q,d)::T) n d t) (f:Answers n→ℝ≥0) :
    (Chain.bet n d f).value T=f t:=by
  induction n generalizing P T d q with
  | zero =>
    change f default=f t
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    have h:=fresh (P:=P) (q:=q) (d:=d) (clean_prefix (tail:=T) (by simpa using hp))
    rw [Chain.follow] at hr
    obtain ⟨h₀,h₁⟩:=hr
    have hn:lookup (P ++ [(q,d)]) (Chain.key d)=none:=by
      apply List.find?_eq_none.mpr
      intro z hz he
      exact h (List.mem_map.mpr ⟨z,hz,of_decide_eq_true he⟩)
    rw [← List.singleton_append,← List.append_assoc,lookup,List.find?_append,
      show (P ++ [(q,d)]).find? _=none from hn] at h₀
    change lookup T (Chain.key d)=some (Chain.key d,t 0) at h₀
    obtain ⟨_,A,B,rfl,ha⟩:=List.find?_eq_some_iff_append.mp h₀
    have ham:Chain.key d∉A.map Prod.fst:=by
      intro hx
      obtain ⟨v,hv,hvk⟩:=List.mem_map.mp hx
      simpa [hvk] using ha v hv
    rw [Chain.bet,Chain.wait_skip _ _ A _ ham]
    simp only [Chain.wait,Chain.waitValue,ite_true]
    have he:P ++ (q,d)::(A ++ (Chain.key d,t 0)::B) =
        (P ++ (q,d)::A) ++ (Chain.key d,t 0)::B:=by simp
    rw [he] at hp h₁
    rw [ih hp _ h₁,Fin.cons_self_tail]
theorem ignores {n:ℕ} (d:Digest) (f:Answers n→ℝ≥0)
    (L:Log) (q:ByteArray) (r:Digest) (hq:select q ≠ .chain) :
    (Chain.bet n d f).value (L ++ [(q,r)])=(Chain.bet n d f).value L:=by
  induction n generalizing L d with
  | zero => rfl
  | succ n ih =>
    have hk:q≠Chain.key d:=by rintro rfl; exact hq (role d)
    rw [Chain.bet]
    induction L with
    | nil => simp only [List.nil_append,Chain.wait,Chain.waitValue,ite_eq_right hk]
    | cons u L ihL =>
      obtain ⟨u,s⟩:=u
      simp only [List.cons_append,Chain.wait,Chain.waitValue]
      split
      · exact ih _ _ _
      · exact ihL
theorem follow {n:ℕ} {v:Answers n} {e:Digest} {is:List (Fin L.length)}
    (hp : ¬Bad L) (ht:rustTrace L d (List.replicate n []) is e)
    (he:List.ofFn v=answers L is):Chain.follow L n d v:=by
  induction n generalizing is d with
  | zero => trivial
  | succ n ih =>
    cases is with
    | nil => rw [List.replicate_succ] at ht;exact False.elim ht
    | cons i is =>
      rw [List.replicate_succ,rustTrace] at ht
      rw [List.ofFn_succ,answers,List.map_cons] at he
      have hv:v 0=L[i.val].2:=(List.cons.inj he).1
      rw [Chain.follow,hv]
      refine ⟨ProjectedPending.lookup_mem hp ?_,ih ht.2 (List.cons.inj he).2⟩
      rw [key_eq,← ht.1]
      exact List.getElem_mem i.isLt
def test {n:ℕ} (S:Finset (Answers (n+1))) (P:Log) (q:ByteArray) (d:Digest) :
    Extra.Bet :=
  if Bad (P ++ [(q,d)]) then Extra.Bet.none
  else Chain.bet n d fun v => if Fin.cons d v∈S then 1 else 0
theorem average {n:ℕ} (S:Finset (Answers (n+1))) (P:Log) (q:ByteArray) :
    (∑ d,(test S P q d).value (P ++ [(q,d)]))≤mass S * Q:=by
  let f:=fun v:Answers (n+1) => if v∈S then (1:ℝ≥0) else 0
  have hu (d:Digest):(test S P q d).value (P ++ [(q,d)]) ≤
      (∑ v,f (Fin.cons d v)) / Q^n:=by
    by_cases hp:Bad (P ++ [(q,d)])
    · rw [test,ite_eq_left hp]
      exact zero_le
    have hfr:=fresh hp
    have he (n:ℕ) (g:Answers n→ℝ≥0) :
        (Chain.bet n d g).value (P ++ [(q,d)])=(Chain.bet n d g).value []:=by
      cases n with
      | zero => rfl
      | succ n =>
        rw [Chain.bet]
        simpa only [List.append_nil] using Chain.wait_skip (Chain.key d)
          (fun a => Chain.bet n a (fun v => g (Fin.cons a v))) _ [] hfr
    rw [test,ite_eq_right hp,he,Chain.start]
  apply (sum_le_sum fun d _ => hu d).trans
  have hh:(∑ d:Digest,∑ v,f (Fin.cons d v))=(S.card:ℝ≥0):=by
    have he:=Equiv.sum_comp (Fin.consEquiv (fun _ => Digest)) f
    rw [Fintype.sum_prod_type] at he
    exact he.trans (by simp [f])
  rw [← sum_div,hh,mass,Fintype.card_fun,Fintype.card_fin,fintype_card_digest,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  change _≤(S.card:ℝ≥0) / Q^(n+1) * Q
  rw [pow_succ,← div_div,div_mul_cancel₀ _ qpos.ne']
theorem detected {n:ℕ} {v:Answers (n+1)} {S:Finset (Answers (n+1))}
    (hp : ¬Bad (P ++ (q,v 0)::T))
    (hr:Chain.follow (P ++ (q,v 0)::T) n (v 0) (Fin.tail v))
    (hb:(test S P q (v 0)).value (P ++ (q,v 0)::T) < 1):v∉S:=by
  have hp' : ¬Bad (P ++ [(q,v 0)]):=clean_prefix (tail:=T) (by simpa using hp)
  have hu:=fresh hp'
  have he (n:ℕ) (f:Answers n→ℝ≥0) :
      (Chain.bet n (v 0) f).value (P ++ (q,v 0)::T)=(Chain.bet n (v 0) f).value T:=by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Chain.bet,← List.singleton_append,← List.append_assoc]
      exact Chain.wait_skip _ _ _ _ hu
  rw [test,ite_eq_right hp',he,run hp _ hr,Fin.cons_self_tail] at hb
  intro hm
  simp [hm] at hb
end Serial
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontProbe.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast ProjectedTranscript ProjectedSampling ProjectedParser
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
attribute [local irreducible] Fintype.card Finset.univ
namespace Probe
open ProjectedSetup (Both Ready good)
abbrev Gate:=Log→ByteArray→Prop
def price:ℝ≥0:=1/(2048*2^128)
def code (t:Both):=ProjectedCode.Transport.outerRows32 (ProjectedSetup.outer t)
theorem valid {t:Both} (h:good t):ProjectedPack.Valid (code t):=h.1.2.2.1
def root (P:Log) (q:ByteArray):Digest :=
  match P.find? (fun z => decide (z.2=previous q)) with
  | none => default
  | some z => rootSlot z.1
theorem root_eq {P:Log} {cap:ByteArray × Digest} {q:ByteArray}
    (hp : ¬Bad P) (hc:cap∈P) (he:previous q=cap.2):root P q=rootSlot cap.1:=by
  have hn:(P.map Prod.snd).Nodup:=by by_contra h; exact hp (.inr (.inl h))
  rw [root]
  cases h:P.find? (fun z => decide (z.2=previous q)) with
  | none => exact (List.find?_eq_none.mp h cap hc (by simp [he])).elim
  | some z =>
    have hz:z.2=previous q:=by simpa using List.find?_some h
    have heq:=List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some h) hc (hz.trans he)
    rw [heq]
def admits (g:Gate) (P:Log) (q:ByteArray) :=
  g P q∧select q = .chain∧q.size=40
def rate (g:Gate) (P:Log) (q:ByteArray):ℝ≥0 :=
  if admits g P q then price else 0
def issue (g:Gate) (t:Both):Extra.Issue:=fun P q d =>
  if admits g P q then Serial.test (n:=43) (probeBad (wordListAt (code t) P (root P q))) P q d
  else Extra.Bet.none
def bank (g:Gate) (t:Both) (L:Log):=Extra.bank (issue g t) L
theorem empty (g:Gate) (t:Both):bank g t []=0:=rfl
theorem charge (g:Gate) (t:Both) (ht:good t) (L:Log) (q:ByteArray)
    (hl:L.length < logCap):Drift (bank g t) L q (rate g L q):=by
  apply Extra.bank_average _ _ _ hl
  rw [rate]
  by_cases hh:admits g L q
  · simp only [issue,ite_eq_left hh]
    apply (Serial.average _ L q).trans
    apply mul_le_mul_left
    refine (probe_prob (ProjectedPack.list_size (valid ht) _)).trans ?_
    rw [show Nat.choose 940 2=441330 by decide +kernel,price,← NNReal.coe_le_coe]
    push_cast
    norm_num
  · simp [issue,hh,Extra.Bet.none]
theorem issue_setup (g:Gate) (t:Both) (P:Log) (q:ByteArray) (d:Digest)
    (L:Log) (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    (issue g t P q d).value (L ++ [(k,r)])=(issue g t P q d).value L:=by
  rw [issue]
  split
  · rw [Serial.test]
    split
    · rfl
    · exact Serial.ignores _ _ _ _ _ (by rw [hk];decide)
  · rfl
theorem total_setup (g:Gate) (t:Both) (P L:Log) (k:ByteArray) (r:Digest)
    (hk:select k = .setup) :
    Extra.total (L ++ [(k,r)]) (Extra.pool (issue g t) P) =
      Extra.total L (Extra.pool (issue g t) P):=by
  induction P using List.reverseRec with
  | nil => rfl
  | append_singleton P e ih =>
    obtain ⟨q,d⟩:=e
    rw [Extra.pool_append]
    simp only [Extra.total,List.map_cons,List.sum_cons,issue_setup g t P q d L k r hk]
    exact congrArg (_ + ·) ih
theorem fixed (g:Gate) (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    ProjectedSetup.FixedStep (bank g) L q (rate g L q):=by
  intro t ht _ _
  by_cases hq:select q = .setup
  · have hs : ¬admits g L q:=by simp [admits,hq]
    have he (d:Digest):bank g t (L ++ [(q,d)])=bank g t L:=by
      rw [bank,Extra.bank,Extra.pool_append]
      change (issue g t L q d).value (L ++ [(q,d)]) +
        Extra.total (L ++ [(q,d)]) (Extra.pool (issue g t) L)=_
      rw [total_setup _ _ _ _ _ _ hq]
      simp [issue,hs,Extra.Bet.none,bank,Extra.bank]
    simp only [he,const_sum,rate,ite_eq_right hs,add_zero,le_refl]
  · simp only [fun a => ProjectedSetup.other t q a hq]
    exact charge g t ht.codes L q hl
end Probe
end
end Lvm6.ProjectedFront
end
