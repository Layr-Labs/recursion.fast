import LvmWhirMidR
import LvmWhirParamsJ
import LvmCompileCodec
import LvmWhirParams
import LvmWhirParams24
import LvmWhirParamsG
import LvmWhirDoom
import LvmFrontMech
import LvmCompileFinal
import RecursionFast.Library.PaperTheorem
import LvmVerifier
import LvmVerifierS
import LvmXComputes
import LvmFSGen

-- LvmWhirSpecR.lean
section
-- New for lvm2 (WP JB-L, J2): the specification of the WHIR opening with OOD samples, cut at the final residual,
-- under the relativised doom: the twin of `LvmWhirSpecJ` (itself ported from leanVM
-- `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Spec.lean`, formal rev 0b850750) on `LvmWhirPrefixJ`'s prefix, with
-- `LvmWhirLevelFinal.finTailSpec`'s residual read at the end. Changed against `LvmWhirSpecJ`: the doom is `ViolR`
-- for the good root set (`gdRoot`), the precondition is `StackedPreR`, and the post is `PostR`.
/-
  LeanVM.Protocol.Whir.Sound.SpecR
-/


namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd VerifierProgram Finset
section
def LevelPreRL (μ:ℕ) (codes:ℕ→LevelCode) (ℓ₀:ℕ) (w:List E→E) :
    ℕ→ℕ→List Whir.Level→Set (Column μ)→WhirStateT→List (ℕ × ℕ × Word)→Prop
  | _,_,[],_,_,_ => True
  | i,pre,level :: _,Gd,s,cs => LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s cs
noncomputable def finLeadJ (codes:ℕ→LevelCode) (g:ℕ):ℕ→List Whir.Level→ENNReal
  | _,[] => 0
  | i,[level] => (2:ENNReal)⁻¹ ^ g * eQueryFinal (codes i) level.queries
  | i,_ :: next :: rest => finLeadJ codes g (i + 1) (next :: rest)
theorem finLeadJ_le {codes:ℕ→LevelCode} {g:ℕ} {εmax:ENNReal} :
    ∀ (i:ℕ) (levels:List Whir.Level),levelEpsJ codes g i levels≤εmax →
      finLeadJ codes g i levels≤εmax
  | _,[],_ => zero_le
  | _,[_],h => (le_max_left _ _).trans ((le_max_right _ _).trans h)
  | i,_ :: next :: rest,h =>
    finLeadJ_le (i + 1) (next :: rest) ((le_max_right _ _).trans ((le_max_right _ _).trans h))
theorem wordOf_append_of_lt (cs l:List (ℕ × ℕ × Word)) {j:ℕ} (hj:j < cs.length) :
    wordOf (cs ++ l) j=wordOf cs j:=by
  simp [wordOf,List.getElem?_append_left hj]
theorem viewC_ne_nil {c₀ n₀:ℕ} {cs:List (ℕ × ℕ × Word)} (h:n₀≤cs.length) :
    viewC c₀ n₀ cs≠[]:=by
  simp [viewC,h]
theorem viewC_prefix {c₀ n₀:ℕ} {h₁ h:List Ev} (hp:h₁ <+: h)
    (hne:viewC c₀ n₀ (commits h₁)≠[]) :
    ∃ l,viewC c₀ n₀ (commits h)=viewC c₀ n₀ (commits h₁) ++ l:=by
  obtain ⟨l,rfl⟩:=hp
  rw [commits_append,viewC_append (le_length_of_viewC hne)]
  exact ⟨_,rfl⟩
theorem gdNext_stable {c₀ n₀:ℕ} (P:LevelCode) (ℓ j:ℕ) (fs:List E) {μ:ℕ}
    (Gd:Set (Column μ)) {h₁ h:List Ev} (hp:h₁ <+: h)
    (hl:(viewC c₀ n₀ (commits h₁)).length=j + 1) :
    gdNext P ℓ j (viewC c₀ n₀ (commits h₁)) fs Gd=gdNext P ℓ j (viewC c₀ n₀ (commits h)) fs Gd:=by
  obtain ⟨l,hl'⟩:=viewC_prefix hp (by intro he; rw [he] at hl; simp at hl)
  rw [hl']
  have hlane:laneO j (viewC c₀ n₀ (commits h₁) ++ l) P.n=laneO j (viewC c₀ n₀ (commits h₁)) P.n:=by
    funext a v
    simp only [laneO,wordOf_append_of_lt _ l (by omega:j < (viewC c₀ n₀ (commits h₁)).length)]
  simp only [gdNext,ConsAt,hlane]
theorem gdRoot_stable {c₀ n₀ μ:ℕ} (P₀:LevelCode) (Good:Column μ→Prop) {h₁ h:List Ev}
    (hp:h₁ <+: h) (hne:viewC c₀ n₀ (commits h₁)≠[]) :
    gdRoot P₀ Good (viewC c₀ n₀ (commits h₁))=gdRoot P₀ Good (viewC c₀ n₀ (commits h)):=by
  obtain ⟨l,hl'⟩:=viewC_prefix hp hne
  rw [hl']
  simp only [gdRoot,wordOf_append_of_lt _ l (List.length_pos_of_ne_nil hne)]
variable {μ ℓ₀ per c₀ n₀ g:ℕ} {w:List E→E} {codes:ℕ→LevelCode} {εmax T:ENNReal}
noncomputable def nextSpecR {j pre':ℕ} {next:Whir.Level} {rest:List Whir.Level}
    {Gd:Set (Column μ)} {s':WhirStateT} {L:ENNReal}
    (S : ∀ Gd':Set (Column μ),Spec (whirPrefixJ μ per c₀ n₀ g j (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w j (codes j) next.fold pre' Gd' s' (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest) Gd' a h) εmax L T) :
    Spec (whirPrefixJ μ per c₀ n₀ g j (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w j (codes j) next.fold pre'
        (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest)
          (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h)) s'.folds Gd) a h) εmax L T :=
  (specAnchor (Q:=fun h₁ a h ↦ (viewC c₀ n₀ (commits h₁)).length=j + 1 ∧
      s'.folds <+: a.1.1.folds∧PostR μ ℓ₀ w codes c₀ n₀ j pre' (next :: rest)
        (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h₁)) s'.folds Gd) a h) fun h₁ ↦
    specCases ((viewC c₀ n₀ (commits h₁)).length=j + 1)
      (fun hl ↦ (S (gdNext (codes j) next.fold j (viewC c₀ n₀ (commits h₁)) s'.folds Gd)).mono
        (fun h hp ↦ by obtain ⟨rfl,hp⟩:=hp; exact hp) (fun _ _ hp ↦ ⟨hl,hp⟩)
        le_rfl le_rfl le_rfl)
      (fun hl ↦ Spec.dead.mono (fun h hp ↦ by obtain ⟨rfl,hp⟩:=hp; exact hl hp.2.1)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).mono
    (fun _ h ↦ h)
    (fun a h hp ↦ by
      obtain ⟨h₁,hpre,hl,hp⟩:=hp
      rwa [gdNext_stable _ _ _ _ _ hpre hl] at hp) le_rfl le_rfl le_rfl
noncomputable def finPrefixSpecR {i pre:ℕ} {level:Whir.Level} (hw:IsMultiaffine μ w)
    (hℓ₀:ℓ₀≤μ) (hεF:eFold (codes i) level.fold≤εmax) (hT:T≤εmax)
    (Gd:Set (Column μ)) (s:WhirStateT) :
    Spec (whirPrefixJ μ per c₀ n₀ g i [level] s)
      (fun h ↦ LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s.folds <+: a.1.1.folds∧PostR μ ℓ₀ w codes c₀ n₀ i pre [level] Gd a h)
      εmax εmax T :=
  (((specRetFact (R:=fun r ↦ s.folds <+: r.1.folds)
      (foldRoundsSpecR μ ℓ₀ w i (codes i) level.fold pre Gd (viewC c₀ n₀)
        (fun cs ↦ ShapeOK i (codes i) level.fold (viewC c₀ n₀ cs)) hw hℓ₀ hεF level.fold s [])
      fun ha ↦ foldRoundsT_folds_prefix _ _ _ ha).bind' fun r ↦
    specCases (s.folds <+: r.1.folds)
      (fun hr ↦ Spec.congr (p:=(readScalars (2 ^ (μ - r.1.folds.length) - 1 + 1)).bind
          fun res ↦ VerifierProgram.ret (r,res))
        (by rw [Nat.sub_add_cancel Nat.one_le_two_pow])
        (((readNInvSucc (fun cs ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r
            (viewC c₀ n₀ cs)) (T:=T) hT (2 ^ (μ - r.1.folds.length) - 1)).bind fun res ↦
          (Spec.ret (Post:=fun a h ↦ s.folds <+: a.1.1.folds ∧
              PostR μ ℓ₀ w codes c₀ n₀ i pre [level] Gd a h) (εmax:=εmax) (T:=T)
              (r,res)).mono
            (fun _ hp ↦ ⟨hr,goodRes_or_resC hp.2
              (by rw [hp.1,Nat.sub_add_cancel Nat.one_le_two_pow])⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
          (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl))
      (fun hr ↦ Spec.dead.mono (fun _ hp ↦ hr hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2⟩,by simp⟩) (fun _ _ h ↦ h) le_rfl hεF le_rfl).congr
    (whirPrefixJ_one μ per c₀ n₀ g i level s).symm
noncomputable def levelsSpecR (hw:IsMultiaffine μ w) (hℓ₀:ℓ₀≤μ) (hc:c₀ < n₀)
    (hper:1≤per) (hg:g≤192) (hT:T≤εmax) :
    (levels:List Whir.Level)→(i pre:ℕ)→LadderArithJ μ per codes i pre levels →
      levelEpsJ codes g i levels≤εmax→(Gd:Set (Column μ))→(s:WhirStateT) →
      Spec (whirPrefixJ μ per c₀ n₀ g i levels s)
        (fun h ↦ LevelPreRL μ codes ℓ₀ w i pre levels Gd s (viewC c₀ n₀ (commits h)))
        (fun a h ↦ s.folds <+: a.1.1.folds∧PostR μ ℓ₀ w codes c₀ n₀ i pre levels Gd a h)
        εmax εmax T
  | [],i,pre,_,_,Gd,s => (Spec.fail (Pre:=fun h ↦ LevelPreRL μ codes ℓ₀ w i pre [] Gd s
        (viewC c₀ n₀ (commits h)))
      (Post:=fun a h ↦ s.folds <+: a.1.1.folds∧PostR μ ℓ₀ w codes c₀ n₀ i pre [] Gd a h)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  | [_],_,_,_,hε,Gd,s => finPrefixSpecR hw hℓ₀ ((le_max_left _ _).trans hε) hT Gd s
  | level :: next :: rest,i,pre,hA,hε,Gd,s =>
    midSpecR ⟨hw,hℓ₀,hA.1,by
        have:=hA.2.2.2.2.2
        cases rest <;> exact this.1,hA.2.1,by
        have:=hA.2.2.2.2.2
        cases rest <;> exact this.2.1,hc,hper,hA.2.2.2.2.1⟩ hg
      ((le_max_left _ _).trans ((le_max_left _ _).trans hε))
      ((le_max_right _ _).trans ((le_max_left _ _).trans hε)) hA.2.2.1 hA.2.2.2.1
      ((le_max_left _ _).trans ((le_max_right _ _).trans hε))
      (fun s' ↦ nextSpecR fun Gd' ↦ levelsSpecR hw hℓ₀ hc hper hg hT (next :: rest) (i + 1)
        (pre + level.fold) hA.2.2.2.2.2 ((le_max_right _ _).trans ((le_max_right _ _).trans hε))
        Gd' s') s
open Classical in
noncomputable def stackedPrefixSpecR {cfg:WhirConfig} {level:Whir.Level}
    {rest:List Whir.Level} (Good:Column cfg.μ→Prop) (claims:List StackClaim)
    (hcl : ∀ c∈claims,IsMultiaffine cfg.μ c.1) (hc:cfg.levels=level :: rest)
    (hℓ:level.fold=laneBits) (hμ:laneBits≤cfg.μ) (hκ₀:(codes 0).κ=cfg.μ - laneBits)
    (hcn:cfg.c₀ < cfg.n₀) (hper:1≤cfg.per) (hg:cfg.grind≤192)
    (hA:LadderArithJ cfg.μ cfg.per codes 0 0 cfg.levels)
    (hε:whirEpsJ codes cfg.grind cfg.levels≤εmax) :
    Spec (stackPrefixJ cfg claims)
      (fun h ↦ StackedPreR cfg.toUdConfig (codes 0) Good claims (commits h))
      (fun x h ↦ PostR cfg.μ laneBits
        (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codes
        cfg.c₀ cfg.n₀ 0 0 cfg.levels (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h)))
        x.2 h)
      εmax (eBatch claims.length (codes 0)) (finLeadJ codes cfg.grind 0 cfg.levels):=by
  have S0:Spec VerifierProgram.sampleChallenge
      (fun h ↦ StackedPreR cfg.toUdConfig (codes 0) Good claims (commits h))
      (fun ρ h ↦ WhirPreR cfg.toUdConfig (codes 0) Good
        (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
        (dot (powers ρ claims.length) (claims.map (·.2))) (commits h)) εmax
      (eBatch claims.length (codes 0) + 0) 0 :=
    Spec.sampleE (eBatch claims.length (codes 0)) fun h₀ hp ↦ by
      have hb:=card_batch_bad_le_R (codes 0) hκ₀ rfl hμ Good claims _ hp.2.2.2
      rw [eBatch,ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((Finset.card_le_card fun ρ hρ ↦ ?_).trans
        (hb.trans (le_of_eq (mul_comm _ _)))))
      rw [Finset.mem_filter] at hρ ⊢
      refine ⟨Finset.mem_univ _,?_⟩
      have hρ2:=hρ.2
      simp only [commits_sample] at hρ2
      by_contra hno
      exact hρ2 ⟨hp.1,hp.2.1,hp.2.2.1,fun q hq hng hh ↦ hno ⟨q,hq,hng,hh⟩⟩
  have hT:finLeadJ codes cfg.grind 0 cfg.levels≤εmax:=finLeadJ_le 0 cfg.levels hε
  have F0:=fun ρ:E ↦
    (roundPolyInv (WhirPreR cfg.toUdConfig (codes 0) Good
        (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
        (dot (powers ρ claims.length) (claims.map (·.2))))
        (dot (powers ρ claims.length) (claims.map (·.2))) (T:=εmax) le_rfl).bind' fun quad ↦
      (specAnchor (Q:=fun h₁ a h ↦ viewC cfg.c₀ cfg.n₀ (commits h₁)≠[] ∧
          (([]:List E) <+: a.1.1.folds∧PostR cfg.μ laneBits
            (fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)) codes
            cfg.c₀ cfg.n₀ 0 0 cfg.levels
            (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h₁))) a h)) fun h₁ ↦
        specCases (viewC cfg.c₀ cfg.n₀ (commits h₁)≠[])
          (fun hne ↦ (levelsSpecR (ℓ₀:=laneBits)
              (w:=fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point))
              (isMultiaffine_batched claims hcl ρ) hμ hcn hper hg hT cfg.levels 0 0 hA hε
              (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h₁)))
              ⟨dot (powers ρ claims.length) (claims.map (·.2)),quad,[],[]⟩).mono
            (fun h hp ↦ by
              obtain ⟨rfl,hq,hpre⟩:=hp
              rw [hc]
              show LevelPreR cfg.μ laneBits _ 0 (codes 0) level.fold 0 _ _ _
              rw [hℓ]
              exact levelPre_zeroR (codes 0) hκ₀ hμ Good _ _ quad _ hpre hq)
            (fun _ _ hp ↦ ⟨hne,hp⟩) le_rfl le_rfl le_rfl)
          (fun hne ↦ Spec.dead.mono (fun h hp ↦ by
              obtain ⟨rfl,-,hpre⟩:=hp
              exact hne (viewC_ne_nil (le_of_eq hpre.2.1.symm)))
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)).bind' fun a ↦
        (Spec.ret (Post:=fun x h ↦ PostR cfg.μ laneBits
          (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codes
          cfg.c₀ cfg.n₀ 0 0 cfg.levels (gdRoot (codes 0) Good (viewC cfg.c₀ cfg.n₀ (commits h)))
          x.2 h) (εmax:=εmax) (T:=finLeadJ codes cfg.grind 0 cfg.levels) (ρ,a)).mono
          (fun h hp ↦ by
            obtain ⟨h₁,hpre,hne,-,hp⟩:=hp
            rwa [gdRoot_stable _ _ hpre hne] at hp)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  exact (Spec.bind S0 F0).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
noncomputable def stackedPrefixRec20JSpec (Good:Column cfgRec20J.μ→Prop)
    (claims:List StackClaim) (hcl : ∀ c∈claims,IsMultiaffine cfgRec20J.μ c.1) :
    Spec (stackPrefixJ cfgRec20J claims)
      (fun h ↦ StackedPreR cfgRec20J.toUdConfig (codesRec20J 0) Good claims (commits h))
      (fun x h ↦ PostR cfgRec20J.μ laneBits
        (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point)) codesRec20J
        cfgRec20J.c₀ cfgRec20J.n₀ 0 0 cfgRec20J.levels
        (gdRoot (codesRec20J 0) Good (viewC cfgRec20J.c₀ cfgRec20J.n₀ (commits h))) x.2 h)
      ((2:ENNReal)⁻¹ ^ 128) (eBatch claims.length (codesRec20J 0))
      ((2:ENNReal)⁻¹ ^ 14 * eQueryFinal (codesRec20J 1) 77) :=
  stackedPrefixSpecR Good claims hcl rfl rfl (by norm_num [cfgRec20J]) rfl
    (by norm_num [cfgRec20J]) (by norm_num [cfgRec20J]) (by norm_num [cfgRec20J])
    ladderArith_rec20J (le_of_add_margin whirEps_rec20J)
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirSuffixR.lean
section
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the relativised opening after the residual)
-/

namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd VerifierProgram Finset
section
variable {μ ℓ₀ per c₀ n₀ g:ℕ} {dir:Bool} {w:List E→E} {i:ℕ} {P:LevelCode}
  {level:Whir.Level} {pre:ℕ} {εmax:ENNReal}
noncomputable def finSuffixSpecR (H:FinHyp μ ℓ₀ per c₀ n₀ w P level pre) (hg:g≤192)
    (hQlt:eQueryFinal P level.queries < 1)
    (hεQ:(2:ENNReal)⁻¹ ^ g * eQueryFinal P level.queries≤εmax) (hεT:eTail≤εmax)
    (a:(WhirStateT × List E) × List E) :
    Spec (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w i level a)
      (fun h ↦ ResC μ ℓ₀ w i P level.fold pre a.1 a.2 (viewC c₀ n₀ (commits h)))
      (fun _ _ ↦ False) εmax ((2:ENNReal)⁻¹ ^ g * eQueryFinal P level.queries) 0 :=
  Spec.congr (p:=(grindPre g).bind fun _ ↦
      (queryFragG g per (μ - a.1.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i)).bind fun gg ↦ finFinish μ ℓ₀ dir w i level a.1 a.2 gg.1 gg.2.1 gg.2.2)
    (by
      simp only [finSuffixJ]
      congr 1
      funext _
      exact (query_bindG' per g (cidx c₀ n₀ i) _ _ _).symm)
    ((grindPreInv (fun cs ↦ ResC μ ℓ₀ w i P level.fold pre a.1 a.2 (viewC c₀ n₀ cs)) g hεQ).bind
      fun _ ↦ finQuerySpec H hg hQlt hεT a.1 a.2)
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirParamsJp.lean
section
/-
  LeanVM.Protocol.Whir.Sound (lvm2: J2′ parameters)
-/


section
/-
  LeanVM.Protocol.Whir.Sound (lvm2: Johnson parameters, P8)
-/
/-!
# P8's WHIR parameters at the Johnson radius
| opening | `μ` | levels `(ℓ, R, t)` | codes `(κ, R, A, L)` | `g` | OOD |
|---|---|---|---|---|---|
| `cfgMain23J n₀` (J1, J2) | 23 | (6,1,33) (4,2,17) (4,3,11) | (17,1,185368,7824) (13,2,16387,2048) (9,3,1451,311) | 4 | yes |
| `cfgRec18J` (J2) | 18 | (6,3,11) (3,3,11) | (12,3,11588,2536) (9,3,1451,311) | 4 | yes |
| `cfgRec18U` (J1, UD) | 18 | (6,3,20) (3,3,20) | UD `(12,3)`, `(9,3)` | 4 | no |
The UD P8 counts were 39/24/20. Every group escapes with at most `2^-20` (`whirEps_main23J`,
`whirEps_rec18J`, `whirEps_rec18U`); the stacked specifications follow at `εmax = 2^-20`.
-/
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd JBAgreement JB.CodingTheory.InterleavedJohnson
set_option exponentiation.threshold 512
section
noncomputable def codeJ17R1:LevelCode where
  κ:=17
  R:=1
  h64:=by norm_num
  hκ:=by norm_num
  hR:=le_rfl
  thr:=185368
  listMax:=7824
  mcaMax:=68400721784918219337510
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 18) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ13R2:LevelCode where
  κ:=13
  R:=2
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=16387
  listMax:=2048
  mcaMax:=41501378278656884591
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 15) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ9R3:LevelCode where
  κ:=9
  R:=3
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=1451
  listMax:=311
  mcaMax:=25895136904035245
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ12R3:LevelCode where
  κ:=12
  R:=3
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=11588
  listMax:=2536
  mcaMax:=105950756791715464161
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 15) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codesRec18J:ℕ→LevelCode
  | 0 => codeJ12R3
  | _ => codeJ9R3
noncomputable def codesRec18U:ℕ→LevelCode
  | 0 => LevelCode.ud 12 3 (by norm_num) (by norm_num) (by norm_num)
  | _ => LevelCode.ud 9 3 (by norm_num) (by norm_num) (by norm_num)
def cfgRec18J:WhirConfig:=⟨⟨18,[⟨6,3,11⟩,⟨3,3,11⟩],8,1,2,false,4⟩,true⟩
def cfgRec18U:WhirConfig:=⟨⟨18,[⟨6,3,20⟩,⟨3,3,20⟩],8,1,2,false,4⟩,false⟩
theorem eps_P8J :
    eFold codeJ17R1 6≤(2:ENNReal)⁻¹ ^ 21∧eFold codeJ13R2 4≤(2:ENNReal)⁻¹ ^ 21 ∧
    eFold codeJ9R3 4≤(2:ENNReal)⁻¹ ^ 21∧eFold codeJ12R3 6≤(2:ENNReal)⁻¹ ^ 21 ∧
    eFold codeJ9R3 3≤(2:ENNReal)⁻¹ ^ 21 ∧
    eOod codeJ13R2 17≤(2:ENNReal)⁻¹ ^ 21∧eOod codeJ9R3 13≤(2:ENNReal)⁻¹ ^ 21 ∧
    eOod codeJ9R3 12≤(2:ENNReal)⁻¹ ^ 21 ∧
    eQuery codeJ17R1 codeJ13R2 33≤(2:ENNReal)⁻¹ ^ 16 ∧
    eQuery codeJ13R2 codeJ9R3 17≤(2:ENNReal)⁻¹ ^ 16 ∧
    eQueryFinal codeJ9R3 11≤(2:ENNReal)⁻¹ ^ 16 ∧
    eQuery codeJ12R3 codeJ9R3 11≤(2:ENNReal)⁻¹ ^ 16:=by
  refine ⟨eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,
    eFold_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,
    eQuery_le_of _ _ _ _ ?_,eQuery_le_of _ _ _ _ ?_,eQueryFinal_le_of _ _ _ ?_,
    eQuery_le_of _ _ _ _ ?_⟩ <;>
    norm_num [codeJ17R1,codeJ13R2,codeJ9R3,codeJ12R3,LevelCode.n,Nat.choose_two_right]
theorem eps_rec18U:eFold (codesRec18U 0) 6≤(2:ENNReal)⁻¹ ^ 21 ∧
    eFold (codesRec18U 1) 3≤(2:ENNReal)⁻¹ ^ 21 ∧
    eQueryUd (codesRec18U 0) (codesRec18U 1) 20≤(2:ENNReal)⁻¹ ^ 16 ∧
    eQueryFinal (codesRec18U 1) 20≤(2:ENNReal)⁻¹ ^ 16:=by
  refine ⟨eFold_ud_le _ _ ?_,eFold_ud_le _ _ ?_,eQueryUd_ud_le _ _ ?_,eQueryFinal_ud_le _ _ ?_⟩ <;>
    simp only [udMca,mcaUd,udThr] <;> norm_num
theorem ladderArith_rec18J :
    LadderArithJ cfgRec18J.μ cfgRec18J.per codesRec18J 0 0 cfgRec18J.levels:=by
  obtain ⟨-,-,-,-,-,-,-,o0,-,-,q1,q0⟩:=eps_P8J
  have h:=inv_two_pow_lt_one (c:=16) (by norm_num)
  exact ⟨rfl,rfl,o0.trans_lt (inv_two_pow_lt_one (by norm_num)),q0.trans_lt h,
    by norm_num [cfgRec18J,codesRec18J,codeJ12R3],
    rfl,rfl,q1.trans_lt h,by norm_num [cfgRec18J,codesRec18J,codeJ9R3]⟩
theorem ladderArith_rec18U :
    LadderArithUd cfgRec18U.μ cfgRec18U.per codesRec18U 0 0 cfgRec18U.levels:=by
  obtain ⟨-,-,q0,q1⟩:=eps_rec18U
  have h:=inv_two_pow_lt_one (c:=16) (by norm_num)
  exact ⟨rfl,rfl,q0.trans_lt h,by norm_num [cfgRec18U,codesRec18U],le_rfl,
    rfl,rfl,q1.trans_lt h,by norm_num [cfgRec18U,codesRec18U]⟩
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd JBAgreement JB.CodingTheory.InterleavedJohnson
set_option exponentiation.threshold 512
section
noncomputable def codeJ13R2p:LevelCode where
  κ:=13
  R:=2
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=16410
  listMax:=304
  mcaMax:=144114095172611933
  facts:=codeFacts_johnson (domain _ _ _) (216187 / 2 ^ 30) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ12R2:LevelCode where
  κ:=12
  R:=2
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=8195
  listMax:=1024
  mcaMax:=2593599402341678809
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 14) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ8R3:LevelCode where
  κ:=8
  R:=3
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=727
  listMax:=153
  mcaMax:=1620249964965508
  facts:=codeFacts_johnson (domain _ _ _) (1 / 2 ^ 11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codesRec20Jp:ℕ→LevelCode
  | 0 => codeJ13R2p
  | _ => codeJ9R3
noncomputable def codesRec18Jp:ℕ→LevelCode
  | 0 => codeJ12R2
  | _ => codeJ8R3
def cfgRec20Jp:WhirConfig:=⟨⟨19,[⟨6,2,115⟩,⟨4,3,77⟩],8,1,2,false,14⟩,true⟩
def cfgRec18Jp:WhirConfig:=⟨⟨18,[⟨6,2,17⟩,⟨4,3,11⟩],8,1,2,false,4⟩,true⟩
theorem eps_rec20Jp:eFold codeJ13R2p 6≤(2:ENNReal)⁻¹ ^ 130 ∧
    eFold codeJ9R3 4≤(2:ENNReal)⁻¹ ^ 130∧eOod codeJ9R3 13≤(2:ENNReal)⁻¹ ^ 170 ∧
    eQuery codeJ13R2p codeJ9R3 115≤7 * (2:ENNReal)⁻¹ ^ 117 ∧
    eQueryFinal codeJ9R3 77≤7 * (2:ENNReal)⁻¹ ^ 117:=by
  refine ⟨eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,
    eQuery_le_mul_of _ _ _ _ _ ?_,eQueryFinal_le_mul_of _ _ _ _ ?_⟩ <;>
    norm_num [codeJ13R2p,codeJ9R3,LevelCode.n,Nat.choose_two_right]
theorem whirEps_rec20Jp :
    whirEpsJ codesRec20Jp cfgRec20Jp.grind cfgRec20Jp.levels + (2:ENNReal)⁻¹ ^ 131 ≤
      (2:ENNReal)⁻¹ ^ 128:=by
  obtain ⟨f0,f1,o0,q0,q1⟩:=eps_rec20Jp
  refine add_margin_le ?_
  simp only [whirEpsJ,cfgRec20Jp,levelEpsJ,max_le_iff]
  exact ⟨⟨le_seven_of (by norm_num) f0,le_seven_of (by norm_num) o0⟩,disc7 q0,
    le_seven_of (by norm_num) f1,disc7 q1,le_seven_of (by norm_num) eTail_le⟩
theorem ladderArith_rec20Jp :
    LadderArithJ cfgRec20Jp.μ cfgRec20Jp.per codesRec20Jp 0 0 cfgRec20Jp.levels:=by
  obtain ⟨-,-,o0,q0,q1⟩:=eps_rec20Jp
  exact ⟨rfl,rfl,o0.trans_lt (inv_two_pow_lt_one (by norm_num)),q0.trans_lt seven_inv_lt_one,
    by norm_num [cfgRec20Jp,codesRec20Jp,codeJ13R2p],
    rfl,rfl,q1.trans_lt seven_inv_lt_one,by norm_num [cfgRec20Jp,codesRec20Jp,codeJ9R3]⟩
theorem eps_rec18Jp:eFold codeJ12R2 6≤(2:ENNReal)⁻¹ ^ 21 ∧
    eFold codeJ8R3 4≤(2:ENNReal)⁻¹ ^ 21∧eOod codeJ8R3 12≤(2:ENNReal)⁻¹ ^ 21 ∧
    eQuery codeJ12R2 codeJ8R3 17≤(2:ENNReal)⁻¹ ^ 16 ∧
    eQueryFinal codeJ8R3 11≤(2:ENNReal)⁻¹ ^ 16:=by
  refine ⟨eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,
    eQuery_le_of _ _ _ _ ?_,eQueryFinal_le_of _ _ _ ?_⟩ <;>
    norm_num [codeJ12R2,codeJ8R3,LevelCode.n,Nat.choose_two_right]
theorem ladderArith_rec18Jp :
    LadderArithJ cfgRec18Jp.μ cfgRec18Jp.per codesRec18Jp 0 0 cfgRec18Jp.levels:=by
  obtain ⟨-,-,o0,q0,q1⟩:=eps_rec18Jp
  have h:=inv_two_pow_lt_one (c:=16) (by norm_num)
  exact ⟨rfl,rfl,o0.trans_lt (inv_two_pow_lt_one (by norm_num)),q0.trans_lt h,
    by norm_num [cfgRec18Jp,codesRec18Jp,codeJ12R2],
    rfl,rfl,q1.trans_lt h,by norm_num [cfgRec18Jp,codesRec18Jp,codeJ8R3]⟩
theorem candidates_rec20Jp_ncard_le (W:Word) :
    (Candidates 19 2 (codesRec20Jp 0).thr W).ncard≤304 :=
  candidates_ncard_le (codesRec20Jp 0) (by norm_num) rfl rfl W
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirParamsJ23.lean
section
/-
  LeanVM.Protocol.Whir.Sound (lvm2 roll 8: ν = 23)
-/

/-!
# `C_main` at ν = 23 (B1)
| opening | `μ` | levels `(ℓ, R, t)` | codes `(κ, R, A, L)` | `g` |
|---|---|---|---|---|
| `cfgMain23Jq n₀` (P20, B1) | 23 | (6,2,115) (4,3,77) (4,4,58) | `codeJ17R2` (17,2,263206,124), `codeJ13R3` (13,3,23261,231), `codeJ9R4` (9,4,2051,615) | 14 |
(`cfgMain23J` is P8's; hence `Jq`.) B1-P3P4 [exact]: worst group level 0's queries `2^-128.330 ≤ εS`; folds
`≤ 2^-130, 2^-132, 2^-130`; OOD `≤ 2^-173, 2^-170`; queries before the discount `2^-114.330, 2^-115.072,
2^-115.918`; level 2 needs 58 queries (57 gives `2^-127.92`). `L₀ = 124·304 = 37,696`.
* `codeJ17R2`, `codeJ9R4`, `codesMain23Jq`, **`cfgMain23Jq`**;
* **`eps_main23Jq`** (L-D: eight inequalities by `eFold_le_of`, `eOod_le_of`, `eQuery_le_mul_of`,
  `eQueryFinal_le_mul_of`);
* from it: **`whirEps_main23Jq`** (margin form, `+ 2^-131 ≤ 2^-128`), `ladderArith_main23Jq`,
  `stackedMain23JqSpec`; `candidates_main23Jq_ncard_le` (`≤ 124`), `L0_main23Jq`.
-/
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd JBAgreement JB.CodingTheory.InterleavedJohnson
set_option exponentiation.threshold 512
section
noncomputable def codeJ17R2:LevelCode where
  κ:=17
  R:=2
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=263206
  listMax:=124
  mcaMax:=144115041830655840
  facts:=codeFacts_johnson (domain _ _ _) (135955 / 2 ^ 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codeJ9R4:LevelCode where
  κ:=9
  R:=4
  h64:=by norm_num
  hκ:=by norm_num
  hR:=by norm_num
  thr:=2051
  listMax:=615
  mcaMax:=576450765148488047
  facts:=codeFacts_johnson (domain _ _ _) (40437 / 2 ^ 28) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold johnsonThreshold; norm_num) (by norm_num [denominator])
    (by norm_num [listBound,denominator])
noncomputable def codesMain23Jq:ℕ→LevelCode
  | 0 => codeJ17R2
  | 1 => codeJ13R3
  | _ => codeJ9R4
def cfgMain23Jq (n₀:ℕ):WhirConfig :=
  ⟨⟨23,[⟨6,2,115⟩,⟨4,3,77⟩,⟨4,4,58⟩],8,0,n₀,false,14⟩,true⟩
theorem eps_main23Jq:eFold codeJ17R2 6≤(2:ENNReal)⁻¹ ^ 130 ∧
    eFold codeJ13R3 4≤(2:ENNReal)⁻¹ ^ 132∧eFold codeJ9R4 4≤(2:ENNReal)⁻¹ ^ 130 ∧
    eOod codeJ13R3 17≤(2:ENNReal)⁻¹ ^ 173∧eOod codeJ9R4 13≤(2:ENNReal)⁻¹ ^ 170 ∧
    eQuery codeJ17R2 codeJ13R3 115≤7 * (2:ENNReal)⁻¹ ^ 117 ∧
    eQuery codeJ13R3 codeJ9R4 77≤7 * (2:ENNReal)⁻¹ ^ 117 ∧
    eQueryFinal codeJ9R4 58≤7 * (2:ENNReal)⁻¹ ^ 117:=by
  refine ⟨eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eFold_le_of _ _ _ ?_,eOod_le_of _ _ _ ?_,
    eOod_le_of _ _ _ ?_,eQuery_le_mul_of _ _ _ _ _ ?_,eQuery_le_mul_of _ _ _ _ _ ?_,
    eQueryFinal_le_mul_of _ _ _ _ ?_⟩ <;>
    norm_num [codeJ17R2,codeJ13R3,codeJ9R4,LevelCode.n,Nat.choose_two_right]
theorem whirEps_main23Jq (n₀:ℕ) :
    whirEpsJ codesMain23Jq (cfgMain23Jq n₀).grind (cfgMain23Jq n₀).levels + (2:ENNReal)⁻¹ ^ 131 ≤
      (2:ENNReal)⁻¹ ^ 128:=by
  obtain ⟨f0,f1,f2,o0,o1,q0,q1,q2⟩:=eps_main23Jq
  refine add_margin_le ?_
  simp only [whirEpsJ,cfgMain23Jq,levelEpsJ,codesMain23Jq,max_le_iff]
  exact ⟨⟨le_seven_of (by norm_num) f0,le_seven_of (by norm_num) o0⟩,disc7 q0,
    ⟨le_seven_of (by norm_num) f1,le_seven_of (by norm_num) o1⟩,disc7 q1,
    le_seven_of (by norm_num) f2,disc7 q2,le_seven_of (by norm_num) eTail_le⟩
theorem ladderArith_main23Jq (n₀:ℕ) :
    LadderArithJ (cfgMain23Jq n₀).μ (cfgMain23Jq n₀).per codesMain23Jq 0 0 (cfgMain23Jq n₀).levels:=by
  obtain ⟨-,-,-,o0,o1,q0,q1,q2⟩:=eps_main23Jq
  have h:=seven_inv_lt_one
  have ho:=inv_two_pow_lt_one (c:=170) (by norm_num)
  exact ⟨rfl,rfl,o0.trans_lt (inv_two_pow_lt_one (by norm_num)),q0.trans_lt h,
    by norm_num [cfgMain23Jq,codesMain23Jq,codeJ17R2],
    rfl,rfl,o1.trans_lt ho,q1.trans_lt h,by norm_num [cfgMain23Jq,codesMain23Jq,codeJ13R3],
    rfl,rfl,q2.trans_lt h,by norm_num [cfgMain23Jq,codesMain23Jq,codeJ9R4]⟩
noncomputable def stackedMain23JqSpec (n₀:ℕ) (hn₀:0 < n₀) (claims:List StackClaim)
    (hcl : ∀ c∈claims,IsMultiaffine (cfgMain23Jq n₀).μ c.1) (T:ENNReal) :
    Spec (verifyStackedJ (cfgMain23Jq n₀) claims)
      (fun h ↦ StackedPreUd (cfgMain23Jq n₀).toUdConfig (codesMain23Jq 0) claims (commits h))
      (fun _ _ ↦ False) ((2:ENNReal)⁻¹ ^ 128) (eBatch claims.length (codesMain23Jq 0)) T :=
  stackedSpecJ claims hcl rfl rfl rfl (by norm_num [cfgMain23Jq]) rfl hn₀ (by norm_num [cfgMain23Jq])
    (by norm_num [cfgMain23Jq]) (ladderArith_main23Jq n₀) (le_of_add_margin (whirEps_main23Jq n₀)) T
theorem candidates_main23Jq_ncard_le (W:Word) :
    (Candidates 23 2 (codesMain23Jq 0).thr W).ncard≤124 :=
  candidates_ncard_le (codesMain23Jq 0) (by norm_num) rfl rfl W
theorem L0_main23Jq:124 * 304=37696:=by norm_num
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmCertSGen.lean
section
-- WP-14 (ASM). New for lvm (BLUEPRINT §7.1–7.2, A15, A16): the `S` branch's scheme for WP-5's
-- compiler, the top-level shape of the IOP verifier `P_S`, the doom root, the witness of an
-- accepted `S` proof, and a generic `KCert` from a whole-program `Spec` (leanVM
-- `Spec.toCertOfLead`, `LV/formal/lean_vm/LeanVM/Protocol/Compile/SpecRules/Cert.lean`, ported as
-- `LvmSpecRulesCert`; the top-level shape follows leanVM `EndToEnd/Sound/Assemble.lean`'s
-- `realSpec`: the commitments' doom, then the phases, then the stacked openings).















section
namespace Lvm.T
open RecursionFast
open RecursionFast.WitnessSending (encode decode encodeF)
open scoped NNReal
def piSz:ℕ:=Lvm.piSize Lvm.P20
def subWith (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg):Submission where
  V:=Vwith VS
  P:=fun _ _ w => .ret (encodeF w)
  E:=E
  ext:=ext
  ε:=((1 / 2 ^ 128:ℚ≥0):ℝ≥0)
  δ:=((0:ℚ≥0):ℝ≥0)
  qV:=qVlvm
  fuel:=Lvm.X.fuel
section Facts
variable (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg)
theorem subWith_acc:(subWith VS E ext).acc=accV VS:=acc_eq VS _ rfl rfl
theorem subWith_ε:(subWith VS E ext).ε=(2:ℝ≥0)⁻¹ ^ 128:=by
  simp only [subWith]; push_cast; rw [one_div,inv_pow]
theorem subWith_δ:(subWith VS E ext).δ=0:=by simp [subWith]
end Facts
def SSound (VS:SProg) (E:Digest→Proof→Log→Option Wit) (vk:Digest):Prop :=
  ∃ (Sc:Lvm.FS.Scheme) (K:Lvm.FS.KCert Sc (Rel (accV VS vk))),
    Nonempty (Lvm.FS.Scheme.Fmt K)∧Lvm.FS.Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128 ∧
    (∀ L c π,isS π=true→(VS vk c π).runLog L=some true→(Sc.V c π).runLog L=some true) ∧
    (∀ L c π,isS π=true→L.length≤logCap→Lvm.FS.Scheme.μ K L < 1 →
      (Sc.V c π).runLog L=some true →
      (∃ w,E c π L=some w∧Rel (accV VS vk) c w)∨E c π L=Sc.Ex K.ext c π L)
theorem ks_subWith (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg)
    (hq : ∀ H vk c π,isS π=true→((VS vk c π).queries H).length≤qVlvm)
    (hEW : ∀ c π L,isS π=false→E c π L=decode π) (vk:Digest) (hS:SSound VS E vk) :
    KS (Rel ((subWith VS E ext).acc vk)) ((subWith VS E ext).V vk) (subWith VS E ext).E
      (subWith VS E ext).ε (subWith VS E ext).qV:=by
  obtain ⟨Sc,K,⟨F⟩,hε,hV,hE⟩:=hS
  rw [subWith_acc,subWith_ε]
  have k:=(Lvm.FS.KState.congr (Lvm.FS.Scheme.kstate_of_kcert K F) (V':=Vwith VS vk) (E':=E) (by
    intro L c π hl hμ hacc
    replace hμ:=(Lvm.FS.Scheme.muC_lt_one hμ).2
    cases h:isS π
    · left
      obtain ⟨w,hw,hR⟩:=V_W_runLog VS vk c π h hacc
      exact ⟨w,by rw [hEW c π L h,hw],hR⟩
    · rw [V_S VS vk c π h] at hacc
      have hv:=hV L c π h hacc
      rcases hE L c π h hl hμ hv with hw | he
      · exact .inl hw
      · exact .inr ⟨hv,he⟩)).mono (max_le hε F.εCap_le)
  exact k.ks fun H c π => V_queries_le VS H (hq H) vk c π
theorem certificate_subWith (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg)
    (hq : ∀ H vk c π,isS π=true→((VS vk c π).queries H).length≤qVlvm)
    (hc:Computes ext E Lvm.X.fuel) (hsz:ext.body.size≤progCap)
    (hEW : ∀ c π L,isS π=false→E c π L=decode π) (hS : ∀ vk,SSound VS E vk) :
    Certificate (subWith VS E ext) where
  secure vk:=ks_subWith VS E ext hq hEW vk (hS vk)
  complete vk:=by
    rw [subWith_δ]; exact complete VS _ rfl rfl rfl vk
  computes:=hc
  cap:=⟨by rw [subWith_ε]; rfl,by rw [subWith_δ]; exact zero_le,show qVlvm≤2 ^ 16 by decide,
    Lvm.X.fuel_le_budget,hsz⟩
def BoundsOK (D:Declared) (S:Submission):Prop :=
  S.ε≤D.ε∧S.δ≤D.δ∧S.qV≤D.qV ∧ ∀ t,S.fuel t≤D.fuel t∧D.fuel t≤extractorBudget t
theorem certificateR_of {D:Declared} {S:Submission} (hC:Certificate S) (hb:BoundsOK D S) :
    CertificateR D S:=⟨hC,hb⟩
theorem boundsOK_claim (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg) :
    BoundsOK ⟨(1:ℝ≥0) / 340282366920938463463374607431768211456,(0:ℝ≥0) / 1,16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext):=by
  refine ⟨?_,by simp [subWith],le_of_eq rfl,fun t => ⟨le_of_eq ?_,?_⟩⟩
  · simp only [subWith]; push_cast; norm_num
  · simp [subWith,Lvm.X.fuel,Lvm.X.fuelBase,Lvm.X.fuelPerWord]
  · simp only [extractorBudget]; omega
def OpenWith (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg):Prop :=
  (∀ H vk c π,isS π=true→((VS vk c π).queries H).length≤qVlvm)∧Computes ext E Lvm.X.fuel ∧
    ext.body.size≤progCap∧(∀ c π L,isS π=false→E c π L=decode π) ∧
    ∀ vk,SSound VS E vk
theorem certificateR_claim (VS:SProg) (E:Digest→Proof→Log→Option Wit) (ext:XProg)
    (h:OpenWith VS E ext) :
    CertificateR ⟨(1:ℝ≥0) / 340282366920938463463374607431768211456,(0:ℝ≥0) / 1,16384,
      fun t => 70368744177664 + 8192 * t⟩ (subWith VS E ext) :=
  certificateR_of (certificate_subWith VS E ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (boundsOK_claim VS E ext)
end Lvm.T
end
end
