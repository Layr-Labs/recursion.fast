import ProjectedFrontSafe
import ProjectedFrontEvidence

-- ProjectedFrontStake.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four
open ProjectedTerminalWire (event)
open ProjectedOrigin (Anchor)
open scoped Classical NNReal ENNReal
noncomputable section
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open Finset
attribute [local irreducible] Fintype.card Finset.univ
namespace Arith
variable {α:Type} {prog:VerifierProgram α}
  {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
  {ε U T:ℝ≥0∞} (A:Spec prog Pre Post ε U T)
  {l:List Ev} {k:E→VerifierProgram α}
  {L P:Log} {q:ByteArray} {d:Digest}
def amount (l:List Ev):=(A.V [] l).toNNReal
theorem draw_bound (hr:prog.Reach [] l) (ha:prog.after l=some (.sample k)) :
    ∑ d:Digest,amount A (l ++ [.sample (chalOf d)])≤amount A l * Q:=by
  have hv : ∀ c∈(univ:Finset E),A.V [] (l ++ [.sample c]) ≠ ⊤ :=
    fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (A.le_one _ _)
  have hp:A.V [] l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (A.le_one _ _)
  have hn:(2:ℝ≥0∞)^192 * A.V [] l ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) hp
  have hx:=mul_le_mul_of_nonneg_left (A.sample hr ha)
    (show (0:ℝ≥0∞)≤(Fintype.card E:ℝ≥0∞) from zero_le)
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _),one_mul,BF64.card_ext3,Nat.cast_pow,Nat.cast_ofNat] at hx
  have hy:=ENNReal.toNNReal_mono hn hx
  rw [ENNReal.toNNReal_mul,ENNReal.toNNReal_pow,ENNReal.toNNReal_ofNat] at hy
  rw [chalOf_sum (fun c => amount A (l ++ [Ev.sample c]))]
  unfold amount
  rw [← ENNReal.toNNReal_sum hv]
  refine (mul_le_mul_of_nonneg_left hy zero_le).trans_eq ?_
  rw [← mul_assoc,← pow_add,show (64:ℕ) + 192=256 from rfl,mul_comm]
def constant (x:ℝ≥0):Extra.Bet:=⟨fun _ => x,fun _ _ _ => le_of_eq (const_sum _)⟩
def stake:VerifierProgram α→List Ev→Digest→Extra.Bet
  | .sample k,l,d => Chain.wait (Chain.key d)
      (fun a => stake (k (chalOf a)) (l ++ [.sample (chalOf a)]) a)
  | .ret _,l,_ | .fail,l,_ | .read _,l,_ | .grind _ _,l,_ | .commit _ _ _,l,_ | .query _ _ _,l,_ => constant (amount A l)
theorem initial {u:VerifierProgram α} (hr:prog.Reach [] l)
    (ha:prog.after l=some u) (d:Digest) :
    (stake A u l d).value []≤amount A l:=by
  induction u generalizing l d with
  | sample k ih =>
    rw [stake]
    change (∑ a:Digest,(stake A (k (chalOf a)) (l ++ [.sample (chalOf a)]) a).value []) / Q≤_
    rw [div_le_iff₀ qpos]
    refine le_trans (sum_le_sum ?_) (draw_bound A hr ha)
    intro a _
    exact ih (chalOf a) (hr.sample _ ha)
      (by rw [VerifierProgram.after_append_single _ ha,VerifierProgram.after,VerifierProgram.after]) a
  | _ => rw [stake];exact le_rfl
theorem ignore (u:VerifierProgram α) (l:List Ev) (d:Digest)
    (L:Log) (q:ByteArray) (r:Digest) (hq:select q ≠ .chain) :
    (stake A u l d).value (L ++ [(q,r)])=(stake A u l d).value L:=by
  induction u generalizing l L d with
  | sample k ih =>
    have hk:q≠Chain.key d:=by rintro rfl;exact hq (Serial.role d)
    rw [stake]
    induction L with
    | nil => simp only [List.nil_append,Chain.wait,Chain.waitValue,ite_eq_right hk]
    | cons v L ihL =>
      obtain ⟨u,s⟩:=v
      simp only [List.cons_append,Chain.wait,Chain.waitValue]
      split
      · exact ih _ _ _ _
      · exact ihL
  | _ => rw [stake];rfl
theorem skip (u:VerifierProgram α) (l:List Ev) (d:Digest) (L R:Log)
    (h:Chain.key d∉L.map Prod.fst) :
    (stake A u l d).value (L ++ R)=(stake A u l d).value R:=by
  cases u with
  | sample => rw [stake];exact Chain.wait_skip _ _ _ _ h
  | _ => rw [stake];rfl
def launch (l:List Ev) (k:E→VerifierProgram α)
    (P:Log) (q:ByteArray) (d:Digest):Extra.Bet :=
  if ProjectedTranscript.Bad (P ++ [(q,d)]) then Extra.Bet.none
  else stake A (k (chalOf d)) (l ++ [.sample (chalOf d)]) d
theorem launch_average (hr:prog.Reach [] l) (ha:prog.after l=some (.sample k))
    (P:Log) (q:ByteArray) :
    ∑ d,(launch A l k P q d).value (P ++ [(q,d)])≤amount A l * Q:=by
  refine le_trans (sum_le_sum ?_) (draw_bound A hr ha)
  intro d _
  rw [launch]
  split
  · exact zero_le
  · rename_i h
    rw [← List.append_nil (P ++ _),skip A _ _ d _ _ (Serial.fresh h)]
    exact initial A (hr.sample _ ha) (by rw [VerifierProgram.after_append_single _ ha,VerifierProgram.after,VerifierProgram.after]) d
theorem advance {a:Digest} (hc : ¬ProjectedTranscript.Bad L)
    (h:(Chain.key d,a)∈L) (ht:(stake A (.sample k) l d).value L < 1) :
    (stake A (k (chalOf a)) (l ++ [.sample (chalOf a)]) a).value L < 1:=by
  have hh:=ProjectedPending.lookup_mem hc h
  obtain ⟨_,B,C,he,hb⟩:=List.find?_eq_some_iff_append.mp hh
  have hk:Chain.key d∉B.map Prod.fst:=by
    intro hx
    obtain ⟨v,hv,hvk⟩:=List.mem_map.mp hx
    simpa [hvk] using hb v hv
  rw [stake,he,Chain.wait_skip _ _ _ _ hk] at ht
  simp only [Chain.wait,Chain.waitValue,ite_true] at ht
  rw [he] at hc ⊢
  have hf:=Serial.fresh (P:=B) (q:=Chain.key d) (d:=a)
    (clean_prefix (tail:=C) (by simpa using hc))
  rw [show B ++ (Chain.key d,a)::C=(B ++ [(Chain.key d,a)]) ++ C by simp,skip A _ _ _ _ _ hf]
  exact ht
end Arith
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontBank.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four
open ProjectedTerminalWire (event)
open ProjectedOrigin (Anchor)
open scoped Classical NNReal ENNReal
noncomputable section
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open Finset
attribute [local irreducible] Fintype.card Finset.univ
namespace Arith
open ProjectedSetup (Both)
def price:ℝ≥0:=1600/(2048*2^128)
def charge (P:Log) (q:ByteArray):ℝ≥0:=if group P q then price else 0
def candidate (t:Both) (P:Log) (c:Frame) :=
  chosen (wordListAt (Probe.code t) P c.root) c.b
def contract (t:Both) (P:Log) (c:Frame) (hf:flagB=true) :=
  phaseSpecOne hf c.x c.y (candidate t P c)
structure Test (t:Both) (P:Log) (q:ByteArray) where
  info:Info
  cert:evidence P q info
  valid:flagB=true
  next:E→VerifierProgram PhaseOutput
  ready:(phase info.front.x info.front.y).Reach [] info.events
  draw:(phase info.front.x info.front.y).after info.events=some (.sample next)
  cheap:amount (contract t P info.front valid) info.events≤price
def Test.opening {t:Both} {P:Log} {q:ByteArray} (a:Test t P q) (d:Digest) :=
  launch (contract t P a.info.front a.valid) a.info.events a.next P q d
def issue (t:Both):Extra.Issue:=fun P q d =>
  if h:Nonempty (Test t P q) then (Classical.choice h).opening d else Extra.Bet.none
def cost (t:Both) (L:Log):=Extra.bank (issue t) L
theorem empty (t:Both):cost t []=0:=rfl
theorem step (t:Both) (P:Log) (q:ByteArray) (hl:P.length < logCap) :
    Drift (cost t) P q (charge P q):=by
  apply Extra.bank_average _ _ _ hl
  by_cases hh:Nonempty (Test t P q)
  · let a:=Classical.choice hh
    simp only [issue,dite_eq_left hh,charge,ite_eq_left a.cert.group]
    exact (launch_average (contract t P a.info.front a.valid) a.ready a.draw P q).trans
      (mul_le_mul_left a.cheap _)
  · simp [issue,hh,Extra.Bet.none]
theorem ignores (t:Both) (P:Log) (q:ByteArray) (d:Digest)
    (L:Log) (k:ByteArray) (r:Digest) (hk:select k = .setup) :
    (issue t P q d).value (L ++ [(k,r)])=(issue t P q d).value L:=by
  rw [issue]
  split
  · unfold Test.opening
    rw [launch]
    split
    · rfl
    · exact ignore _ _ _ _ _ _ _ (by rw [hk]; decide)
  · rfl
theorem total_setup (t:Both) (P L:Log) (q:ByteArray) (d:Digest)
    (hq:select q = .setup) :
    Extra.total (L ++ [(q,d)]) (Extra.pool (issue t) P) =
      Extra.total L (Extra.pool (issue t) P):=by
  induction P using List.reverseRec with
  | nil => rfl
  | append_singleton P e ih =>
    obtain ⟨k,r⟩:=e
    rw [Extra.pool_append]
    simp only [Extra.total,List.map_cons,List.sum_cons,ignores t P k r L q d hq]
    exact congrArg (_ + ·) ih
theorem fixed (P:Log) (q:ByteArray) (hl:P.length < logCap) :
    ProjectedSetup.FixedStep cost P q (charge P q):=by
  intro t ht _ _
  by_cases hs:select q = .setup
  · have hn : ¬group P q:=by
      rintro ⟨_,_,_,h⟩
      have hh:=h.1
      rw [hs] at hh;contradiction
    have hz : ¬Nonempty (Test t P q):=fun h => hn (Classical.choice h).cert.group
    have he (d:Digest):cost t (P ++ [(q,d)])=cost t P:=by
      rw [cost,Extra.bank,Extra.pool_append]
      change (issue t P q d).value (P ++ [(q,d)]) +
        Extra.total (P ++ [(q,d)]) (Extra.pool (issue t) P)=_
      rw [total_setup _ _ _ _ _ hs]
      simp [issue,hz,Extra.Bet.none,cost,Extra.bank]
    simp only [he,const_sum,charge,ite_eq_right hn,add_zero,le_refl]
  · simp only [fun a => ProjectedSetup.other t q a hs]
    exact step t P q hl
variable {t:Both} {P L:Log} {q:ByteArray}
theorem Test.unique (hc : ¬ProjectedTranscript.Bad P) (u v:Test t P q):u=v:=by
  have he:=Arith.unique hc u.cert v.cert
  cases u with
  | mk i hu hf k hr h₁ hb =>
    cases v with
    | mk i' hv hf' k' hr' h₂ hb' =>
      dsimp only at he
      cases he
      rw [h₁] at h₂
      cases h₂
      rfl
theorem Test.safe (u:Test t P q) (hc : ¬ProjectedTranscript.Bad L) (ht:cost t L < 1)
    {d:Digest} {S:Log} (he:L=P++(q,d)::S) :
    (stake (contract t P u.info.front u.valid) (u.next (chalOf d))
      (u.info.events ++ [.sample (chalOf d)]) d).value L < 1:=by
  have hb : ¬ProjectedTranscript.Bad P:=clean_prefix (tail:=(q,d)::S) (by rwa [←he])
  have hb' : ¬ProjectedTranscript.Bad (P ++ [(q,d)]) :=
    clean_prefix (tail:=S) (by rw [he] at hc; simpa using hc)
  rw [cost,he] at ht
  have hu:=Extra.protected_bet (P:=P) (S:=S) ht
  have hn:Nonempty (Test t P q):=⟨u⟩
  rw [issue,dite_eq_left hn,Test.unique hb (Classical.choice hn) u,Test.opening,launch,
    ite_eq_right hb',←he] at hu
  exact hu
end Arith
end
end Lvm6.ProjectedFront
end
