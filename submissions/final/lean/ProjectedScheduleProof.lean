import ProjectedScalarSchedule
import ProjectedScalarReverse
namespace Lvm6.ProjectedScheduleProof
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset ProjectedScalar
open ProjectedScalar.Probe ProjectedScalar.Gain ProjectedScalar.SoundFold
open ProjectedRun ProjectedRun.PairData
open LeanVM.Protocol.Whir (bitsEquiv)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
attribute [local irreducible] Fintype.card Finset.univ
variable (s:Stage)
def small (i d ℓ:ℕ) (A:Finset (Draws E2 d ℓ)):Prop :=
  A.card * (s.bound i).choose 2 * q^ℓ ≤
    q.choose 3 * (s.size^3 * (d^ℓ * Fintype.card (Draws E2 d ℓ)))
def draws (i:ℕ) (P:E2→E2→Prop):Prop :=
  ∃ X:Finset E2,fraction X≤scalarPrice s i ∧ ∀ x∉X,
  ∃ B:Finset E2,fraction B≤batchPrice s i ∧ ∀ β∉B,P x β
theorem draws_admits {t u:Ticket} {i:ℕ} {P Q:E2→E2→Prop}
    (ht:raw t=scalarPrice s i) (hu:raw u=batchPrice s i)
    (h:draws s i P) (step:∀ x β,P x β→Q x β):
    admits t fun x:E2 => admits u (Q x):=by
  obtain ⟨X,hX,h⟩:=h
  refine ⟨X,hX.trans_eq ht.symm,?_⟩
  intro x hx
  obtain ⟨B,hB,h⟩:=h x hx
  exact ⟨B,hB.trans_eq hu.symm,fun β hβ => step x β (h β hβ)⟩
variable {d ℓ i b:ℕ}
open ProjectedScalar.Fold ProjectedScalar.Claim
/-- The exceptional probe set depends on the received word. The prover
    can choose messages after the probes and before the two scalar draws. -/
theorem dropped {W:Type} [AddCommGroup W] [Module E2 W] [DecidableEq W]
    (hi:i≤3) (hℓ:ℓ=4+i%2) (A₀:ℕ) (hA₀:s.agreement≤A₀)
    (w:Word E2 (Table E2 d) W (Fin s.n)) (U:E2→Finset (Table E2 d))
    (hu:∀ x,(U x).card≤s.size)
    (hall:∀ x u,A₀+s.stepLoss i≤(child w x u).card→u∈U x):
    ∃ A:Finset (Draws E2 d ℓ),small s i d ℓ A ∧
    ∀ t∉A,∀ (w₀ w₁:Table E2 d) (σ:E2) (a:Fin ℓ→Tape 2) (g:Tape 2),
      let p:=stepMessage t w₀ w₁ σ a g
      draws s i fun x β => ∀ u,A₀+s.stepLoss i≤(child w x u).card→
        outgoing p x β u→predecessor w p A₀ (s.stepLoss i) x u:=by
  have hb:2≤s.bound i:=by interval_cases i <;> cases s <;> decide +kernel
  have lim:limit w.sites.card A₀ (s.stepLoss i)≤s.bound i:=by
    unfold Stage.bound
    apply Nat.div_le_div_right
    have hn:w.sites.card≤s.n:=by simpa using card_le_univ w.sites
    omega
  obtain ⟨A,ha,h⟩:=recover w A₀ (s.stepLoss i) (s.bound i) s.size ℓ hb lim U hu hall
  rw [card_E2] at ha
  refine ⟨A,ha,?_⟩
  intro t ht w₀ w₁ σ a g p
  obtain ⟨X,hX,hx⟩:=h t ht p (fun v j => mle_apply (t j) v)
  refine ⟨X,?_,?_⟩
  · rw [fraction,card_E2,scalarPrice]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hX) (by positivity)
  intro x hx'
  obtain ⟨B,hB,hβ⟩:=hx x hx'
  refine ⟨B,?_,hβ⟩
  rw [fraction,card_E2,batchPrice,← hℓ]
  exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact_mod_cast hB) (by positivity)
variable {E:Encoder E2 (2^s.m) s.n} {D:Encoder E2 s.n (2^s.m)}
theorem inner_step (hi:i<3) (hℓ:ℓ=4+i%2) (A₀:ℕ) (hA₀:s.agreement≤A₀)
    (hd:Function.LeftInverse D E)
    (hl:listBound (LinearMap.range E) s.agreement s.size)
    (Ω:Finset (Fin s.n)) (Y:Group E2 (b*2) s.n) (hb:2^s.m*b=2^d):
    ∃ A:Finset (Draws E2 d ℓ),small s i d ℓ A ∧
    ∀ t∉A,∀ S:State E2 (b*2) (2^s.m) s.n,S.Y=Y →
    ∀ (a:Fin ℓ→Tape 2) (g:Tape 2), draws s i fun x β =>
      pullsLoss (LinearMap.range E) Ω A₀ (s.stepLoss i) D S (scalarStep S t a g x β)
        (projectRows (diag b x)):=by
  let e:=Descent.indices s.m b d hb
  have hq:=(field_room s).1.trans_eq card_E2.symm
  obtain ⟨A,ha,h⟩:=dropped s (Nat.le_of_lt hi) hℓ A₀ hA₀
    (Descent.received E e Ω Y) (Descent.candidates E e Ω Y s.agreement)
    (Descent.count hd hl hq e Ω Y)
    (fun _ _ hu => mem_filter.mpr ⟨mem_univ _,(hA₀.trans (Nat.le_add_right _ _)).trans hu⟩)
  refine ⟨A,ha,?_⟩
  intro t ht S hS a g
  subst Y
  obtain ⟨X,hX,hx⟩:=h t ht (Descent.flatten e (halves S.a).1) (Descent.flatten e (halves S.a).2)
    S.σ a g
  refine ⟨X,hX,?_⟩
  intro x hx'
  obtain ⟨B,hB,hβ⟩:=hx x hx'
  exact ⟨B,hB,fun β hβ' => Descent.of_predecessors_loss hd Ω hb (s.stepLoss i) S t a g x β (hβ β hβ')⟩
end
end Lvm6.ProjectedScheduleProof
namespace Lvm6.ProjectedScheduleProof
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset ProjectedScalar
open ProjectedScalar.Probe ProjectedScalar.Gain ProjectedScalar.SoundFold
open ProjectedRun ProjectedRun.PairData
open LeanVM.Protocol.Whir (bitsEquiv)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
attribute [local irreducible] Fintype.card Finset.univ
open ProjectedScalar.Fold ProjectedScalar.Claim
variable (s:Stage) {E:Encoder E2 (2^s.m) s.n} {D:Encoder E2 s.n (2^s.m)}
theorem repair (hd:Function.LeftInverse D E)
    {Ω:Finset (Fin s.n)} {S:State E2 16 (2^s.m) s.n} {T:State E2 2 (2^s.m) s.n}
    {fold:Group E2 16 s.n→Group E2 2 s.n}
    (hf:pullsLoss (LinearMap.range E) Ω s.agreement (s.cumLoss 3) D S T fold)
    (t:Draws E2 s.m 5) (a:Fin 5→Tape 2) (g:Tape 2) (x β:E2)
    (hp:let e:=(bitsEquiv s.m).symm
        let w:=terminalRow E e Ω T
        let p:=stepMessage t (weightRow e T 0) (weightRow e T 1) T.σ a g
        ∀ u,(s.agreement + s.cumLoss 3) + s.stepLoss 3≤(child w x u).card→
          outgoing p x β u→predecessor w p (s.agreement + s.cumLoss 3) (s.stepLoss 3) x u):
    exit s E D (bitsEquiv s.m).symm Ω S T fold t a g x β:=by
  intro u ha he
  let e:=(bitsEquiv s.m).symm
  have hsum:s.cumLoss 3 + s.stepLoss 3=s.loss:=s.cumLoss_four
  have ha':(s.agreement + s.cumLoss 3) + s.stepLoss 3≤(child (terminalRow E e Ω T) x u).card:=by
    have h4:(s.agreement + s.cumLoss 3) + s.stepLoss 3=s.threshold:=by unfold Stage.threshold; omega
    rwa [h4]
  have hout:=(stepWire t (weightRow e T 0) (weightRow e T 1) u T.σ a g x β).mp he
  obtain ⟨v₀,v₁,hu,hA,_,⟨hσ,_⟩,hl⟩:=hp u ha' hout
  have good:valid (LinearMap.range E) Ω (s.agreement + s.cumLoss 3) D T (pairWord E e v₀ v₁):=by
    rw [valid,pair_agree,pair_score hd]
    refine ⟨?_,hA,hσ⟩
    intro i
    fin_cases i
    · exact ⟨v₀ ∘ e,rfl⟩
    · exact ⟨v₁ ∘ e,rfl⟩
  obtain ⟨W,hw,he,hsub,hl3⟩:=hf _ good
  have hkeep:agree Ω T.Y (pairWord E e v₀ v₁) ⊆ child (terminalRow E e Ω T) x u:=by
    rw [pair_agree,hu]
    exact keep (terminalRow E e Ω T) v₀ v₁ x
  refine ⟨W,hw,?_,?_,?_⟩
  · exact hsub.trans (he ▸ hkeep)
  · have htri:child (terminalRow E e Ω T) x u \ agree Ω S.Y W ⊆
        (child (terminalRow E e Ω T) x u \ agree Ω T.Y (pairWord E e v₀ v₁)) ∪
        (agree Ω T.Y (pairWord E e v₀ v₁) \ agree Ω S.Y W):=by
      intro j hj
      simp only [mem_sdiff,mem_union] at hj ⊢
      by_cases hm:j∈agree Ω T.Y (pairWord E e v₀ v₁)
      · exact Or.inr ⟨hm,hj.2⟩
      · exact Or.inl ⟨hj.1,hm⟩
    have hl':(child (terminalRow E e Ω T) x u \ agree Ω T.Y (pairWord E e v₀ v₁)).card≤s.stepLoss 3:=by
      rwa [pair_agree]
    have hc:=(card_le_card htri).trans (card_union_le _ _)
    dsimp only [e] at hc hl' hl3
    omega
  · rw [he,hu]
    simp only [pairWord,Matrix.cons_val_zero,Matrix.cons_val_one,hd _]
    rfl
theorem last_step (hd:Function.LeftInverse D E)
    (hc:ProjectedCode.Whole E s.agreement s.size (cap s))
    (Ω:Finset (Fin s.n)) (Y:Group E2 2 s.n):
    ∃ A:Finset (Draws E2 s.m 5),small s 3 s.m 5 A ∧
    ∀ t∉A,∀ T:State E2 2 (2^s.m) s.n,T.Y=Y →
    ∀ S:State E2 16 (2^s.m) s.n,∀ fold:Group E2 16 s.n→Group E2 2 s.n,
    pullsLoss (LinearMap.range E) Ω s.agreement (s.cumLoss 3) D S T fold →
    ∀ (a:Fin 5→Tape 2) (g:Tape 2), draws s 3 fun x β =>
      exit s E D (bitsEquiv s.m).symm Ω S T fold t a g x β:=by
  let e:=(bitsEquiv s.m).symm
  let W:State E2 2 (2^s.m) s.n:=⟨Y,0,0⟩
  let w:=terminalRow E e Ω W
  obtain ⟨_,hl⟩:=terminal_cert e Ω W hc
  obtain ⟨A,ha,h⟩:=dropped s (i:=3) (ℓ:=5) (by decide) rfl (s.agreement + s.cumLoss 3) (Nat.le_add_right _ _)
    w (listAt w s.agreement) (listAt_le w hl)
    (fun _ _ hu => mem_filter.mpr ⟨mem_univ _,((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hu⟩)
  refine ⟨A,ha,?_⟩
  intro t ht T hT S fold hf a g
  subst Y
  obtain ⟨X,hX,hx⟩:=h t ht (weightRow e T 0) (weightRow e T 1) T.σ a g
  refine ⟨X,hX,?_⟩
  intro x hx'
  obtain ⟨B,hB,hβ⟩:=hx x hx'
  exact ⟨B,hB,fun β hβ' => repair s hd hf t a g x β (hβ β hβ')⟩
end
end Lvm6.ProjectedScheduleProof
namespace Lvm6.ProjectedScheduleProof
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset ProjectedScalar
open ProjectedScalar.Probe ProjectedScalar.Gain ProjectedScalar.SoundFold
open ProjectedRun ProjectedRun.PairData
open LeanVM.Protocol.Whir (bitsEquiv)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
attribute [local irreducible] Fintype.card Finset.univ
variable (s:Stage) {E:Encoder E2 (2^s.m) s.n} {D:Encoder E2 s.n (2^s.m)}
    {Ω:Finset (Fin s.n)} {S:State E2 16 (2^s.m) s.n}
/-- The shared block has to support the odd round for every possible
    preceding even challenge. Its received word depends only on that challenge. -/
theorem resume (hd:Function.LeftInverse D E)
    (hc:ProjectedCode.Whole E s.agreement s.size (cap s))
    (hl:listBound (LinearMap.range E) s.agreement s.size)
    (r:PairData E2 (s.m+2))
    (hf:pullsLoss (LinearMap.range E) Ω s.agreement (s.cumLoss 2) D S (four s S r)
      (projectRows (diag 4 r.xo) ∘ projectRows (diag 8 r.xe))):
    admits (p2 s) fun t:Tape (5*s.m+4) =>
    ∀ ae:Reports,∀ ge:Tape 2,admits (x2 s) fun xe:E2 => admits (b2 s) fun βe:E2 =>
    ∀ de:Tape 4,∀ ee go:Tape 2,admits (x3 s) fun xo:E2 => admits (b3 s) fun βo:E2 =>
    complete s E D Ω S r ⟨t,ae,ge,xe,βe,de,ee,go,xo,βo⟩:=by
  let T:=four s S r
  let f:=projectRows (n:=s.n) (diag 4 r.xo) ∘ projectRows (diag 8 r.xe)
  obtain ⟨A,ha,h⟩:=inner_step s (b:=2) (i:=2) (ℓ:=4) (d:=s.m+1)
    (by decide) rfl (s.agreement + s.cumLoss 2) (Nat.le_add_right _ _) hd hl Ω T.Y (by rw [pow_succ])
  choose B hb h' using fun x:E2 => last_step s hd hc Ω (projectRows (diag 2 x) T.Y)
  obtain ⟨C,hC,hc'⟩:=pair_bound s 2 s.m (Or.inr rfl) rfl A B ha hb
  obtain ⟨_,_,_,_,p,xx,bb,xx',bb'⟩:=schedule s
  refine ⟨C,hC.trans_eq p.symm,?_⟩
  intro t ht ae ge
  obtain ⟨he,ho⟩:=hc' t ht
  refine draws_admits s xx bb (h (evenPoint t) he T rfl ae ge) ?_
  intro xe βe h2 de ee go
  let u:PairData E2 s.m:=⟨t,ae,ge,xe,βe,de,ee,go,0,0⟩
  have hp:=pullsLoss_trans hf h2
  exact draws_admits s xx' bb'
    (h' xe (oddPoint t) (ho xe) (two s S r u) rfl S (projectRows (diag 2 xe) ∘ f) hp
      u.oddAnswer go)
    (fun _ _ hex => hex)
end
end Lvm6.ProjectedScheduleProof
namespace Lvm6.ProjectedScheduleProof
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset ProjectedScalar
open ProjectedScalar.Probe ProjectedScalar.Gain ProjectedScalar.SoundFold
open ProjectedRun ProjectedRun.PairData
open LeanVM.Protocol.Whir (bitsEquiv)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
attribute [local irreducible] Fintype.card Finset.univ
/-- Each pair shares one block of probe coordinates. Its first challenge
    fixes the next received word. The first three folds preserve agreement
    exactly, leaving the stage repair budget for the last fold. -/
theorem certified (s:Stage) (E:Encoder E2 (2^s.m) s.n) (D:Encoder E2 s.n (2^s.m))
    (Ω:Finset (Fin s.n)) (S:State E2 16 (2^s.m) s.n)
    (hd:Function.LeftInverse D E) (hc:ProjectedCode.Whole E s.agreement s.size (cap s))
    (hl:listBound (LinearMap.range E) s.agreement s.size)
    (ok:Tape (reserve s)→Prop)
    (hp:∃ U:Finset (Tape (reserve s)),fraction U≤reserveFee s ∧ ∀ u∉U,ok u) :
    chain s E D Ω S ok:=by
  obtain ⟨A,ha,h⟩:=inner_step s (b:=8) (i:=0) (ℓ:=4) (d:=s.m+2+1)
    (by decide) rfl s.agreement le_rfl hd hl Ω S.Y (by rw [show s.m+2+1=s.m+3 from rfl,pow_add]; rfl)
  choose B hb h' using fun x:E2 => inner_step s (b:=4) (i:=1) (ℓ:=5) (d:=s.m+2)
    (by decide) rfl (s.agreement + s.stepLoss 0) (Nat.le_add_right _ _) hd hl Ω (projectRows (diag 8 x) S.Y) (by rw [pow_add]; rfl)
  obtain ⟨C,hC,hc'⟩:=pair_bound s 0 (s.m+2) (Or.inl rfl) rfl A B ha hb
  obtain ⟨U,hU,hu⟩:=hp
  obtain ⟨Z,hZ,hz⟩:=reserve_price C U
  obtain ⟨xx,bb,xx',bb',_⟩:=schedule s
  refine ⟨Z,?_,?_⟩
  · rw [split]
    exact hZ.trans (add_le_add hC hU)
  intro z hzz
  obtain ⟨ht,hok⟩:=hz z hzz
  refine ⟨hu _ hok,?_⟩
  intro ae ge
  let t:Tape (5*(s.m+2)+4):=fun i => z (Fin.natAdd _ i)
  obtain ⟨he,ho⟩:=hc' t ht
  refine draws_admits s xx bb (h (evenPoint t) he S rfl ae ge) ?_
  intro xe βe h0 de ee go
  let T:=scalarStep (b:=8) S (evenPoint t) ae ge xe βe
  let r:PairData E2 (s.m+2):=⟨t,ae,ge,xe,βe,de,ee,go,0,0⟩
  refine draws_admits s xx' bb' (h' xe (oddPoint t) (ho xe) T rfl r.oddAnswer go) ?_
  intro xo βo h1
  have h01:=pullsLoss_trans h0 h1
  rw [show s.stepLoss 0 + s.stepLoss 1=s.cumLoss 2 by cases s <;> decide] at h01
  exact resume s hd hc hl ⟨t,ae,ge,xe,βe,de,ee,go,xo,βo⟩ h01
end
end Lvm6.ProjectedScheduleProof
