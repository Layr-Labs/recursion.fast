import Lvm6WhirOpen
-- New for lvm6 (WP W1). The candidate seam of WP S (`OpeningIface`, CAND decision) at `P17` (the names
-- are `P18`'s until the port's rename): the level-0 ball `ballD` (W1's decoded Johnson list), the OOD
-- pair `(z₀, y₀)` read from the history after its first commitment (§6.1: `CAP(0)`, `B`, the nonce, 24
-- draws, `E(1)`), the candidates (ball members satisfying claim 0 `q̃(z₀) = y₀`), the pin (the OOD
-- answer present and at most one candidate), and `L₀ = 80` (PARAM's level-0 list).

namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front Finset
def evVal:Ev→E2
  | .sample c => e2OfE c
  | .read x => e2OfE x
  | _ => 0
def firstCommit:List Ev→ℕ
  | [] => 0
  | Ev.commit _ _ _ :: _ => 0
  | _ :: es => firstCommit es + 1
theorem firstCommit_lt : ∀ {h:List Ev},commits h≠[]→firstCommit h < h.length
  | [],hc => absurd rfl hc
  | Ev.commit _ _ _ :: _,_ => by simp [firstCommit]
  | Ev.read _ :: es,hc => by simp only [firstCommit,List.length_cons]; have:=firstCommit_lt (h:=es) (by simpa [commits] using hc); omega
  | Ev.sample _ :: es,hc => by simp only [firstCommit,List.length_cons]; have:=firstCommit_lt (h:=es) (by simpa [commits] using hc); omega
  | Ev.grind _ :: es,hc => by simp only [firstCommit,List.length_cons]; have:=firstCommit_lt (h:=es) (by simpa [commits] using hc); omega
  | Ev.query _ :: es,hc => by simp only [firstCommit,List.length_cons]; have:=firstCommit_lt (h:=es) (by simpa [commits] using hc); omega
theorem firstCommit_append : ∀ {h:List Ev} (l:List Ev),commits h≠[] →
    firstCommit (h ++ l)=firstCommit h
  | [],_,hc => absurd rfl hc
  | Ev.commit _ _ _ :: _,_,_ => rfl
  | Ev.read _ :: es,l,hc => by simp only [List.cons_append,firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.sample _ :: es,l,hc => by simp only [List.cons_append,firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.grind _ :: es,l,hc => by simp only [List.cons_append,firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
  | Ev.query _ :: es,l,hc => by simp only [List.cons_append,firstCommit]; rw [firstCommit_append l (by simpa [commits] using hc)]
def oodZ (h:List Ev):List E2:=((h.drop (firstCommit h + 3)).take 22).map evVal
def oodY (h:List Ev):E2:=(h[firstCommit h + 25]?.map evVal).getD 0
def claim0 (h:List Ev):StackClaim6:=(fun pt ↦ eqPt (oodZ h) pt,oodY h)
def HasOod (h:List Ev):Prop:=commits h≠[]∧firstCommit h + 26≤h.length
theorem HasOod.append {h:List Ev} (hp:HasOod h) (l:List Ev):HasOod (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1,by
    rw [firstCommit_append l hp.1,List.length_append]; have:=hp.2; omega⟩
theorem claim0_append {h:List Ev} (hp:HasOod h) (l:List Ev):claim0 (h ++ l)=claim0 h:=by
  have hf:=firstCommit_append l hp.1
  have hl:=hp.2
  unfold claim0 oodZ oodY
  rw [hf,List.getElem?_append_left (by omega),List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
theorem ballD_append {h:List Ev} (hc:commits h≠[]) (l:List Ev) :
    ballD (h ++ l)=ballD h:=by
  have hw:wordE true 0 (0 + 5) 20 (commits (h ++ l))=wordE true 0 (0 + 5) 20 (commits h):=by
    funext u p
    rw [commits_app]
    simp only [wordE]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ball ladD decD _ (h ++ l)=ball ladD decD _ h
  unfold ball
  simp only [ladD_word,hw]
def candsD (h:List Ev):Set Stack:={q | q∈ballD h∧(claim0 h).Holds 22 q}
def pinnedD (h:List Ev):Prop:=HasOod h∧(candsD h).Subsingleton
theorem candsD_append {h:List Ev} (hp:HasOod h) (l:List Ev):candsD (h ++ l)=candsD h:=by
  unfold candsD
  rw [ballD_append hp.1,claim0_append hp]
theorem ballD_eq (h:List Ev):ballD h=decD '' ↑(tupleList (domE 20 (by norm_num))
    (wordE true 0 (0 + 5) 20 (commits h)) (374305 - 5) (2 ^ 17 - 1 + 5)):=by
  show ball ladD decD _ h=_
  unfold ball
  congr 1
  ext U
  simp only [Set.mem_setOf_eq,Finset.mem_coe,mem_tupleList]
  rfl
theorem ballD_card (h:List Ev):(ballD h).Finite∧(ballD h).ncard≤95:=by
  rw [ballD_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _),(Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel
noncomputable def ID:OpeningIface where
  cands:=candsD
  pinned:=pinnedD
  pinned_append h l hp:=⟨hp.1.append l,by rw [candsD_append hp.1]; exact hp.2⟩
  pinned_sub _ hp:=hp.2
  ball:=ballD
  L₀:=95
  ball_card h _:=ballD_card h
  ball_append h l hp:=ballD_append hp.1.1 l
  cands_append h l hp:=candsD_append hp.1 l
  cands_sub _ _ hq:=hq.1
def Itriv:OpeningIface where
  cands _ := ∅
  pinned _:=True
  pinned_append _ _ _:=trivial
  pinned_sub _ _:=Set.subsingleton_empty
  ball _ := ∅
  L₀:=0
  ball_card _ _:=⟨Set.finite_empty,by simp⟩
  ball_append _ _ _:=rfl
  cands_append _ _ _:=rfl
  cands_sub _:=le_rfl
def padN (n:ℕ) (y:List E2):List E2:=List.ofFn fun i:Fin n ↦ y.getD i 0
theorem padN_cons (n:ℕ) (X:E2) (x:List E2):padN (n + 1) (X :: x)=X :: padN n x:=by
  simp [padN,List.ofFn_succ]
theorem eqPt_cons (a₀ X:E2) (a x:List E2) :
    eqPt (a₀ :: a) (X :: x)=(a₀ * X + (1 + a₀) * (1 + X)) * eqPt a x:=by
  simp [eqPt]
theorem MA_eqPt_padN : ∀ (a:List E2),MA a.length fun y ↦ eqPt a (padN a.length y)
  | [] => trivial
  | a₀ :: a => by
    refine ⟨fun X x ↦ ?_,fun X ↦ ?_⟩
    · simp only [List.length_cons,padN_cons,eqPt_cons]
      ring
    · simp only [List.length_cons,padN_cons,eqPt_cons]
      exact MA_mul_const _ (MA_eqPt_padN a)
theorem eqPt_rot (b p:List E2) (hb:b.length=22) (hp:p.length=22) :
    eqPt b (p.drop 5 ++ p.take 5)=eqPt (b.drop 17 ++ b.take 17) p:=by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 17 b]
  conv_rhs => rw [← List.take_append_drop 5 p]
  rw [List.zipWith_append (by simp [hb,hp]),List.zipWith_append (by simp [hb,hp]),
    List.prod_append,List.prod_append,mul_comm]
theorem padD_eq_padN (y:List E2):padD y=padN 22 y:=rfl
theorem MA_w₀ (cl:StackClaim6) (hcl:cl.Multiaffine 22):MA 22 (w₀ cl).2:=by
  have hfun:(w₀ cl).2=fun y ↦ ∑ x:Fin (2 ^ 22),cl.1 (boolPt 22 x) *
      eqPt ((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17) (padN 22 y):=by
    funext y
    show cl.1 ((padD y).drop 5 ++ (padD y).take 5)=_
    have hl:((padD y).drop 5 ++ (padD y).take 5).length=22:=by simp [padD]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rot _ _ (by simp [boolPt]) (by simp [padD]),padD_eq_padN]
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen:((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17).length=22:=by simp [boolPt]
  have:=MA_eqPt_padN ((boolPt 22 x).drop 17 ++ (boolPt 22 x).take 17)
  rwa [hlen] at this
noncomputable def I6 (sh:Shape):OpeningIface:=if openKey sh=true then ID else Itriv
theorem openKey_M {sh:Shape} (hk:openKey sh=true):sh.M=22:=by
  simp only [openKey,Bool.and_eq_true,decide_eq_true_eq] at hk
  rw [hk.1.1.1.1.1.1]
  rfl
theorem openSpec6_W1:Stmt.openSpec6 I6 (whirAt whirP) :=
  Stmt.openSpec6_whirAt fun sh hk ↦ by
    have hI:I6 sh=ID:=if_pos hk
    rw [hI,openKey_M hk]
    intro cl hcl
    exact openSpecD cl (MA_w₀ cl hcl)
end Lvm6.Whir
