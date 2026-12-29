import ProjectedSetupCharge
namespace Lvm6.ProjectedSetup
open Finset RecursionFast Quad.Pending Quad.Tasks.Pay PaperTheorem
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local irreducible] Fintype.card Finset.univ
private theorem terminalBound {α:Type} (B:α→Log→Prop) (f:Log→ℝ≥0)
    (hf : ∀ a L,B a L→1≤f L) (ε:ℝ≥0)
    (h : ∀ L q,q∉L.map Prod.fst→Drift f L q ε) :
    ∀ (p:OProg α) (n:ℕ) (L:Log),
      (∀ H,Consistent H L→(p.queries H).length≤n)→prob B p L≤f L + n*ε
  | .ret x,_,L,_ => by
    rw [prob_ret]
    exact (ind_le (hf x L)).trans le_self_add
  | .query _ _,0,_,ht => (bound_zero ht).elim
  | .query q k,n+1,L,ht => by
    rw [prob]
    split
    · rename_i e he
      exact (terminalBound B f hf ε h _ n L (bound_found he ht)).trans (by gcongr; omega)
    · rename_i hm
      have hd:=h _ _ (find_none_fresh hm)
      calc
        _≤Q⁻¹ * ∑ d:Digest,(f (L ++ [(q,d)]) + n*ε) :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun d _ => terminalBound B f hf ε h _ n _ (bound_fresh hm ht d)) bot_le
        _=Q⁻¹ * ∑ d:Digest,f (L ++ [(q,d)]) + n*ε:=by
          rw [sum_add_distrib,mul_add,RecursionFast.avg_const]
        _≤Q⁻¹ * ((f L + ε) * Q) + n*ε:=add_le_add_left (mul_le_mul_of_nonneg_left hd bot_le) _
        _=_:=by
          rw [mul_comm _ Q,←mul_assoc,inv_mul_cancel₀ qpos.ne',one_mul]
          push_cast
          ring
/-- The lazy random oracle in the contract permits any adaptive sequence,
    including discarded nonce attempts and reordered or repeated requests. -/
theorem setup_probability {α:Type} (p:OProg α) (n:ℕ)
    (h : ∀ H,(p.queries H).length≤n) :
    prob (fun _ L => ¬∃ t,Ready t L) p []≤setupCharge + n*tagCharge:=by
  let F:Both→Log→ℝ≥0:=fun _ _ => 0
  have hz : ∀ t,good t→F t []=0:=fun _ _ => rfl
  have hs (L:Log) (q:ByteArray) (hq:q∉L.map Prod.fst) :
      Drift (expected F) L q tagCharge:=by
    have hs:FixedStep F L q 0:=by
      intro t _ _ _
      simp only [F,sum_const_zero,zero_add,zero_mul,le_refl]
    simpa only [zero_add] using expected_step F hq hs
  have hl (_:α) (L:Log) (hn : ¬ ∃ t,Ready t L):1≤expected F L:=by
    by_contra! ht
    apply hn
    have he:state F L < 1:=by
      by_cases hL:L=[]
      · rw [hL,state_zero]; exact zero_lt_one
      · rwa [state,meter,ite_eq_right hL]
    obtain ⟨t,hr,_⟩:=state_sound F hz he
    exact ⟨t,hr⟩
  exact (terminalBound _ _ hl _ hs p n [] (fun H _ => h H)).trans
    (add_le_add_left (expected_empty F hz) _)
variable (F:Both→Log→ℝ≥0) (G:Log→ℝ≥0)
variable (R:Digest→Wit→Prop) (V:Digest→Proof→OProg Bool)
  (E:Digest→Proof→Log→Option Wit)
def join (hf : ∀ t,good t→F t []=0) (hg:G []=0)
    (hstep : ∀ L q,L.length < logCap→G L < 1→q∉L.map Prod.fst →
      ∃ a b:ℝ≥0,Drift G L q a∧FixedStep F L q b ∧
        a + (b + tagCharge + if L=[] then setupCharge else 0)≤errorCap)
    (hfinal : ∀ L c π,L.length≤logCap→G L < 1 → ∀ t,Ready t L→F t L < 1 →
        (V c π).runLog L=some true → ∃ w,E c π L=some w∧R c w) :
    KState R V E errorCap where
  μ L:=G L + state F L
  empty:=by rw [hg,state_zero,zero_add]
  step:=by
    intro L q hl hμ hq
    have g:=lt_of_le_of_lt le_self_add hμ
    obtain ⟨a,b,ha,hb,hc⟩:=hstep L q hl g hq
    exact (ha.add (state_step F hf hq hb)).trans (mul_le_mul_left (add_le_add_right hc _) _)
  final:=by
    intro L c π hl hμ
    obtain ⟨t,ht,hs⟩:=state_sound F hf (lt_of_le_of_lt le_add_self hμ)
    exact hfinal L c π hl (lt_of_le_of_lt le_self_add hμ) t ht hs
end
end Lvm6.ProjectedSetup
