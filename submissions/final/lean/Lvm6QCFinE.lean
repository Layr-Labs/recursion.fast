import Lvm6QCStmt
import Lvm6WhirWok
import Lvm6QCWhir
import Lvm6QKRound
import LvmE2QWKitSem
import LvmWhirCode
import Lvm6QCVals

-- Lvm6QCFinStmt.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)
def finOpenAt (nf kq ℓ a:ℕ):ℕ:=a + 27 * ℓ + 2 * nf + 9 + 10 + 9 * kq
def layFin (nf kq t κ:ℕ) (lev:Level) (wdI g gq gT ℓ a:ℕ):List OEv :=
  layRounds g ℓ a ++ bl (layItems [.E nf,.B,.G gq,.D kq] (a + 27 * ℓ)) ++
    [.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
    bl (layItems (Lvm6.rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev))
structure FinOutC where
  rc:List RndC
  s:List C2
  ps:List Cell
  tau:List C2
def FpAt {n:ℕ} (Fv:Whir.FinIface E2 n) (G:List C2→List Cell→Cell→BM (List C2)) :
    Prop :=
  ∀ (c:Ctx) (M:Mem) (sc:List C2) (ps:List Cell) (gate:Cell),gate.val M=1 →
    HsA c M (G sc ps gate) fun fs ↦ ∀ p:Fin Fv.t→Fin n,
      posOf M ps=List.ofFn (fun k ↦ (p k:ℕ)) →
        fs.map (ev2 M)=List.ofFn fun k ↦ (Fv.fpoly (sc.map (ev2 M)) Whir.lane0).eval (Fv.dom (p k))
def WAt {ℓ:ℕ} (Pre:Mem→Prop) (w:Whir.WtE.Wt (0 + ℓ))
    (G:List RndC→List C2→Cell→BM C2):Prop :=
  ∀ (c:Ctx) (M:Mem),Pre M → ∀ (rc:List RndC) (rs:List (Whir.Rnd E2)),RndsRep M rc rs →
    rs.length=ℓ → ∀ (τ:List C2),τ.length=w.1 → ∀ (gate:Cell),gate.val M=1 →
      HsA c M (G rc τ gate) fun o ↦ ev2 M o=(Whir.wFolds Whir.WtE ℓ rs w).2 (τ.map (ev2 M))
def WhAt (κ:ℕ) (G:Cell→Cell→BM (List C2)):Prop :=
  ∀ (c:Ctx) (M:Mem) (x gate:Cell),gate.val M=1 →
    HsA c M (G x gate) fun ws ↦ ws.map (ev2 M) =
      (List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits (kToNat (kv M x))))
def FinHarStmt {n:ℕ} (Fv:Whir.FinIface E2 n)
    (G:((Fin (Fv.kq + 1)→C2)→Cell→BM (List Cell)) →
      (List RndC→List Cell→List (List (Option ℕ))→Cell→BM (List C2)) →
      (List C2→List Cell→Cell→BM (List C2))→(List RndC→List C2→Cell→BM C2) →
      ℕ→ℕ→ℕ→ℕ→Level→ℕ→ℕ→C2→Cell→BM FinOutC):Prop :=
  ∀ (fv:List (Whir.Rnd E2)→(Fin Fv.t→Fin n)→List (List K)→Fin Fv.t→E2) posG fvG fpG
    (ℓ:ℕ) (w:Whir.WtE.Wt (0 + ℓ)) (Pre:Mem→Prop) wG,
    PosOK Fv.pos posG →
    (∀ c M rc rs,RndsRep M rc rs→ValsAt c M (fun _ ↦ fv rs) (fun _ ↦ fvG rc)) →
    FpAt Fv fpG→WAt Pre w wG →
    ∀ (g gq gT i κ:ℕ),g≤64→gq≤64→gT≤64→w.1=κ →
    ∀ (lev:Level) (wdI a:ℕ) (σ:E2) (σc:C2) (gate:Cell),
      HarO gate (G posG fvG fpG wG g gT κ ℓ lev wdI a σc gate)
        (Whir.finP Whir.WtE Whir.chalE2 Fv g gq i ℓ fv (Whir.chkE gT κ) w σ)
        (layFin Fv.nf Fv.kq Fv.t κ lev wdI g gq gT ℓ a)
        fun M _ out ↦ Pre M→ev2 M σc=σ→ out=true
def WGlueStmt (G:(List RndC→List C2→Cell→BM C2)→(Cell→Cell→BM (List C2)) →
    List RndC→TailOutC→List RndC→List C2→Cell→BM C2):Prop :=
  ∀ (κ' ℓ' ko t h ℓ:ℕ),0 + ℓ' + κ'=ko + 1 → ∀ (w:Whir.WtE.Wt (0 + ℓ)) (Pre:Mem→Prop)
    wGp whG,Whir.wokE (ko + 1) ℓ w→WAt Pre w wGp→WhAt (ko + 1) whG →
    ∀ (rcP:List RndC) (rs:List (Whir.Rnd E2)) (oc:TailOutC) (o:Whir.TailOut E2 ko t (2 ^ h)),
      rs.length=ℓ →
      WAt (ℓ:=ℓ') (fun M ↦ Pre M∧RndsRep M rcP rs∧TailRep M oc o)
        (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o) (G wGp whG rcP oc)
end Lvm6.QC
end

-- Lvm6QCFin.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)
variable {c:Ctx} {M:Mem}
theorem two_E2:(2:E2)=0:=CharTwo.two_eq_zero
theorem ev2_of_zero {z:C2} (hz:z.val M=0):ev2 M z=0:=by
  show FE2.ringEquivE2 (z.val M)=0
  rw [hz,map_zero]
theorem hsA_pi {α:Type} {ι:Sort _} {m:BM α} {P:ι→α→Prop}
    (h : ∀ i,HsA c M m (P i)):HsA c M m fun o ↦ ∀ i,P i o :=
  fun p hh ha i ↦ h i p hh ha
theorem ev2_getD {z:C2} (hz2:ev2 M z=0) : ∀ (l:List C2) (j:ℕ),
    ev2 M (l.getD j z)=(l.map (ev2 M)).getD j 0
  | [],j => by simp [hz2]
  | x :: l,j => by
    cases j with
    | zero => rfl
    | succ j => exact ev2_getD hz2 l j
theorem getD_of_map {l:List C2} {n:ℕ} {G:ℕ→FE2} (hl:l.map (C2.val M)=(List.range n).map G)
    {j:ℕ} (hj:j < n) (d:C2):(l.getD j d).val M=G j:=by
  have hlen:l.length=n:=by simpa using congrArg List.length hl
  have h:=List.getElem_of_eq hl (by simp only [List.length_map]; omega:j < (l.map (C2.val M)).length)
  simp only [List.getElem_map,List.getElem_range] at h
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h
theorem roundPoly_ev2 {claim c0 c2 r x:C2}
    (hx:x.val M=scStep2 (c0.val M) (c2.val M) (r.val M) (claim.val M)) :
    Whir.roundPoly (ev2 M claim) (ev2 M c0) (ev2 M c2) (ev2 M r)=ev2 M x:=by
  have e:ev2 M x=((ev2 M claim + ev2 M c2) + ev2 M c2 * ev2 M r) * ev2 M r + ev2 M c0:=by
    simp only [ev2,hx,scStep2,FE2.toE2_add,FE2.fe2_mul_eq]
  rw [e,Whir.roundPoly]
  linear_combination (-(ev2 M c0) - ev2 M c2) * ev2 M r * two_E2
theorem sc2_runsSum {g:ℕ} (hg:g≤64) : ∀ (R q:ℕ) (claim:C2),
    Hs c M (sc2 R q claim) fun o ↦ ∀ (Φ Mf:List E2→E2) (τ:List E2) (cl:E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl=ev2 M claim →
          b=decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M))=ev2 M o.2)
  | 0,q,claim => hs_pure fun Φ Mf τ cl ↦ runsO_of_eq rfl (runsO_pure fun hcl ↦ by
      subst hcl
      simp)
  | R + 1,q,claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1,h2⟩ ↦
      hs_bind (sc2_runsSum hg R (q + 14) rc.2) fun res hres ↦ hs_pure fun Φ Mf τ cl ↦ ?_
    have hl:bl (layItems (Lvm6.rep (R + 1) (rnd 2 g)) q)=bl (layItems [.E 1] q) ++
        (bl (layItems [.E 1] (q + 2)) ++ (bl (layItems [.G g,.D 0] (q + 4)) ++
          bl (layItems (Lvm6.rep R (rnd 2 g)) (q + 14)))):=by
      rw [rep_succ,lay_rnd2]
      simp [layItems,bl]
    show RunsO M _ (Whir.readF Whir.chalE2 >>= fun c₀ ↦ Whir.readF Whir.chalE2 >>= fun c₂ ↦
      Whir.chalE2.grp g 0 >>= fun v ↦ Whir.sumP Whir.chalE2 g Φ Mf R (τ ++ [v.getD 0 0])
        (Whir.roundPoly cl c₀ c₂ (v.getD 0 0))) _
    refine runsO_bind' hl (runsO_readF M q) fun c0 hc0 ↦ runsO_bind' rfl (runsO_readF M (q + 2))
      fun c2 hc2 ↦ runsO_bind' rfl (runsO_ground M hg 0 (q + 4)) fun v hv ↦ ?_
    have hr:v.getD 0 0=ev2 M (ld2 (q + 5)):=by rw [hv]; rfl
    rw [hr]
    refine runsO_mono (hres Φ Mf (τ ++ [ev2 M (ld2 (q + 5))]) _) fun b hb hcl ↦ ?_
    rw [hb (by rw [hcl,hc0,hc2]; exact roundPoly_ev2 h2),h1]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]
theorem sc2_runsSumL {g:ℕ} (hg:g≤64) (R q:ℕ) (claim:C2) :
    Hs c M (sc2 R q claim) fun o ↦ o.1.length=R ∧ ∀ (Φ Mf:List E2→E2) (τ:List E2) (cl:E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl=ev2 M claim →
          b=decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M))=ev2 M o.2) :=
  fun p hp ↦ ⟨by rw [(hs_sc2 (c:=c) (M:=M) R q claim p hp).1]; simp [sc2Ans],
    sc2_runsSum hg R q claim p hp⟩
def foldCG (σ:C2) (r:RndC):BM C2 :=
  g2Add σ r.u₀ >>= fun a1 ↦ g2Mul r.α r.w a1 >>= fun a2 ↦ g2Add r.c₁ r.c₀ >>= fun d ↦
    g2Mul r.α d r.c₀ >>= fun b1 ↦ g2Mul r.β b1 r.u₀ >>= fun b2 ↦ g2Mul r.α a2 b2
theorem hs_foldCG (σ:C2) (r:RndC):Hs c M (foldCG σ r) fun x ↦ ∀ rr,RndRep M r rr →
    ev2 M x=Whir.foldClaim (ev2 M σ) rr.α rr.β rr.u₀ rr.w rr.c₀ rr.c₁:=by
  refine hs_bind (hs_g2Add _ _) fun a1 h1 ↦ hs_bind (hs_g2Mul _ _ _) fun a2 h2 ↦
    hs_bind (hs_g2Add _ _) fun d hd ↦ hs_bind (hs_g2Mul _ _ _) fun b1 hb1 ↦
    hs_bind (hs_g2Mul _ _ _) fun b2 hb2 ↦ hs_mono (hs_g2Mul _ _ _) fun x hx rr hr ↦ ?_
  obtain ⟨hu,hw,hc0,hc1,hα,hβ⟩:=hr
  rw [ev2_mul hx,ev2_mul hb2,ev2_mul hb1,ev2_add hd,ev2_mul h2,ev2_add h1,← hu,← hw,← hc0,
    ← hc1,← hα,← hβ]
  simp only [Whir.foldClaim]
  linear_combination (ev2 M r.α * ev2 M r.u₀ + ev2 M r.α * ev2 M r.β * ev2 M r.c₀) * two_E2
def foldsCG:C2→List RndC→BM C2
  | σ,[] => pure σ
  | σ,r :: rc => foldCG σ r >>= fun σ' ↦ foldsCG σ' rc
theorem hs_foldsCG : ∀ (rc:List RndC) (σ:C2),Hs c M (foldsCG σ rc) fun x ↦
    ∀ rs,RndsRep M rc rs→ev2 M x=Whir.foldsC rs.length rs (ev2 M σ)
  | [],σ => hs_pure fun rs hr ↦ by cases hr; rfl
  | r :: rc,σ => hs_bind (hs_foldCG σ r) fun σ' h' ↦ hs_mono (hs_foldsCG rc σ') fun x hx rs hr ↦ by
    cases hr with
    | cons hr1 hr2 =>
      rw [hx _ hr2,h' _ hr1]
      rfl
def chkEqG (x y:C2) (gate:Cell):BM Unit:=g2Add x y >>= fun d ↦ g2Assert d gate
def chkEqsG:List C2→List C2→Cell→BM Unit
  | x :: xs,y :: ys,gate => chkEqG x y gate >>= fun _ ↦ chkEqsG xs ys gate
  | _,_,_ => pure ()
theorem hsA_chkEqsG {gate:Cell} (hg:gate.val M=1) : ∀ xs ys:List C2,
    HsA c M (chkEqsG xs ys gate) fun _ ↦ xs.length=ys.length→xs.map (ev2 M)=ys.map (ev2 M)
  | [],[] => hsA_pure fun _ ↦ rfl
  | [],_ :: _ => hsA_pure fun h ↦ absurd h (by simp)
  | _ :: _,[] => hsA_pure fun h ↦ absurd h (by simp)
  | x :: xs,y :: ys => by
    refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_mono (hsA_g2Assert d gate hg) fun _ h0 ↦ (show ev2 M x=ev2 M y from ?_)) fun _ hxy ↦
      hsA_mono (hsA_chkEqsG hg xs ys) fun _ h hl ↦ ?_
    · have h3:x.val M + y.val M=0:=by rw [← hd]; exact h0
      simp only [ev2]
      congr 1
      linear_combination h3 - fe2_add_self (y.val M)
    · simp only [List.map_cons,hxy,h (by simpa using hl)]
theorem mleL_zero (f:ℕ→E2) (y:List E2) :
    Whir.mleL (κ:=0) (fun u ↦ f (bitsToNat u)) y=f 0:=by
  simp [Whir.mleL,Whir.prodL,bitsToNat]
theorem mleL_succ (κ:ℕ) (f:ℕ→E2) (y:List E2) :
    Whir.mleL (κ:=κ + 1) (fun u ↦ f (bitsToNat u)) y =
      Whir.mleL (κ:=κ) (fun u ↦ (1 - y.headD 0) * f (2 * bitsToNat u) +
        y.headD 0 * f (2 * bitsToNat u + 1)) y.tail:=by
  have hP : ∀ (b:Bool) (u:Fin κ→Bool),
      Whir.prodL (fun i X ↦ if h:i < κ + 1 then
        (if (Fin.cons b u:Fin (κ + 1)→Bool) ⟨i,h⟩ then X else 1 - X) else 1) (κ + 1) y =
      (if b then y.headD 0 else 1 - y.headD 0) *
        Whir.prodL (fun i X ↦ if h:i < κ then (if u ⟨i,h⟩ then X else 1 - X) else 1) κ y.tail:=by
    intro b u
    rw [Whir.prodL]
    congr 1
    congr 1
    funext i X
    by_cases hi:i < κ
    · rw [dif_pos (by omega:i + 1 < κ + 1),dif_pos hi]
      rfl
    · rw [dif_neg (by omega : ¬(i + 1 < κ + 1)),dif_neg hi]
  unfold Whir.mleL
  rw [Whir.sum_cube_succ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  beta_reduce
  rw [hP false u,hP true u,LeanVM.Protocol.Whir.Sound.bitsToNat_cons,
    LeanVM.Protocol.Whir.Sound.bitsToNat_cons]
  simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,↓reduceIte,zero_add]
  rw [add_comm 1 (2 * bitsToNat u)]
  ring
def mleStep (z r:C2) (tab:List C2) (j:ℕ):BM C2 :=
  g2Add (tab.getD (2 * j) z) (tab.getD (2 * j + 1) z) >>= fun d ↦ g2Mul r d (tab.getD (2 * j) z)
def mleG (z:C2):ℕ→List C2→List C2→BM C2
  | 0,tab,_ => pure (tab.getD 0 z)
  | κ + 1,tab,τ => mapB (mleStep z (τ.headD z) tab) (List.range (2 ^ κ)) >>= fun tab' ↦
      mleG z κ tab' τ.tail
theorem hs_mleG {z:C2} (hz:z.val M=0) : ∀ (κ:ℕ) (tab τ:List C2) (f:ℕ→E2),
    (∀ j,j < 2 ^ κ→ev2 M (tab.getD j z)=f j) →
    Hs c M (mleG z κ tab τ) fun o ↦
      ev2 M o=Whir.mleL (κ:=κ) (fun u ↦ f (bitsToNat u)) (τ.map (ev2 M))
  | 0,tab,τ,f,hf => hs_pure (by rw [mleL_zero]; exact hf 0 (by norm_num))
  | κ + 1,tab,τ,f,hf => by
    have hz2:=ev2_of_zero (M:=M) hz
    refine hs_bind (hs_mapB _ (fun j ↦ (τ.headD z).val M * ((tab.getD (2 * j) z).val M +
        (tab.getD (2 * j + 1) z).val M) + (tab.getD (2 * j) z).val M)
      (fun j ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
        rw [hr,hd]) _) fun tab' ht ↦ ?_
    refine hs_mono (hs_mleG hz κ tab' τ.tail (fun j ↦ (1 - (τ.map (ev2 M)).headD 0) * f (2 * j) +
      (τ.map (ev2 M)).headD 0 * f (2 * j + 1)) fun j hj ↦ ?_) fun o ho ↦ ?_
    · have hv:=getD_of_map ht hj z
      have h0:=hf (2 * j) (by rw [pow_succ]; omega)
      have h1:=hf (2 * j + 1) (by rw [pow_succ]; omega)
      have hτ:(τ.map (ev2 M)).headD 0=ev2 M (τ.headD z):=by cases τ <;> simp [hz2]
      have e:ev2 M (tab'.getD j z)=ev2 M (τ.headD z) * (ev2 M (tab.getD (2 * j) z) +
          ev2 M (tab.getD (2 * j + 1) z)) + ev2 M (tab.getD (2 * j) z):=by
        simp only [ev2,hv,FE2.toE2_add,FE2.fe2_mul_eq]
      rw [hτ,← h0,← h1,e]
      linear_combination (ev2 M (τ.headD z) * ev2 M (tab.getD (2 * j) z)) * two_E2
    · have htl:(τ.map (ev2 M)).tail=τ.tail.map (ev2 M):=by cases τ <;> rfl
      rw [ho,mleL_succ,htl]
def finGen {kq:ℕ} (nf t:ℕ) (posG:(Fin (kq + 1)→C2)→Cell→BM (List Cell))
    (fvG:List RndC→List Cell→List (List (Option ℕ))→Cell→BM (List C2))
    (fpG:List C2→List Cell→Cell→BM (List C2)) (wG:List RndC→List C2→Cell→BM C2)
    (_g gT κ ℓ:ℕ) (lev:Level) (wdI a:ℕ) (σc:C2) (gate:Cell):BM FinOutC :=
  let rc:=roundsCells ℓ a
  let sc:=(List.range nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)
  let ao:=finOpenAt nf kq ℓ a
  posG (fun j ↦ ansAt (a + 27 * ℓ + 2 * nf + 9) j) gate >>= fun ps ↦
  fvG rc ps (openRows lev wdI (ao - 4) t) gate >>= fun fs ↦
  fpG sc ps gate >>= fun es ↦
  chkEqsG fs es gate >>= fun _ ↦
  foldsCG σc rc >>= fun σf ↦
  sc2 κ (ao + t * openStride lev) σf >>= fun sr ↦
  g2Zero σc >>= fun z ↦
  mleG z κ sc sr.1 >>= fun mv ↦
  wG rc sr.1 gate >>= fun wv ↦
  g2Mul wv mv sr.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨rc,sc,ps,sr.1⟩
theorem layFin_eq (nf kq t κ:ℕ) (lev:Level) (wdI g gq gT ℓ a:ℕ) :
    layFin nf kq t κ lev wdI g gq gT ℓ a=layRounds g ℓ a ++ (bl (layItems [.E nf] (a + 27 * ℓ)) ++
      ([.b (.d (a + 27 * ℓ + 2 * nf) 0)] ++ (bl (layItems [.G gq,.D kq] (a + 27 * ℓ + 2 * nf + 9)) ++
        ([.o (openRows lev wdI (finOpenAt nf kq ℓ a - 4) t)] ++
          bl (layItems (Lvm6.rep κ (rnd 2 gT)) (finOpenAt nf kq ℓ a + t * openStride lev)))))):=by
  simp only [layFin,layItems,bl,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    List.cons_append,List.nil_append,List.append_nil]
theorem finHar {n:ℕ} (Fv:Whir.FinIface E2 n):FinHarStmt Fv (finGen Fv.nf Fv.t):=by
  intro fv posG fvG fpG ℓ w Pre wG hpos hfv hfp hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate c M hgate
  unfold finGen
  refine hsA_bind (hpos c M _ gate hgate) fun ps hps ↦ ?_
  refine hsA_bind (hsA_pi fun rs ↦ hsA_pi fun (hr:RndsRep M (roundsCells ℓ a) rs) ↦
    hfv c M _ rs hr [] ps _ gate hgate) fun fs hfs ↦ ?_
  refine hsA_bind (hfp c M _ ps gate hgate) fun es hes ↦ ?_
  refine hsA_bind (hsA_chkEqsG hgate fs es) fun _ hEq ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_foldsCG _ σc)) fun σf hσf ↦ ?_
  refine hsA_bind (hsA_of_hs (sc2_runsSumL (M:=M) hgT κ _ σf)) fun sr ⟨hsrl,hsr⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero σc)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_mleG hz κ _ sr.1
    (fun j ↦ (((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)).getD j 0)
    fun j _ ↦ ?_)) fun mv hmv ↦ ?_
  · exact ev2_getD (ev2_of_zero hz) _ j
  refine hsA_bind (hsA_pi fun (hP:Pre M) ↦ hsA_pi fun rs ↦
    hsA_pi fun (hr:RndsRep M (roundsCells ℓ a) rs) ↦ hsA_pi fun (hl:rs.length=ℓ) ↦
      hw c M hP _ rs hr hl sr.1 (hsrl.trans hwκ.symm) gate hgate) fun wv hwv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul wv mv sr.2)) fun e he ↦ ?_
  refine hsA_bind (hsA_g2Assert e gate hgate) fun _ hE ↦ hsA_pure ?_
  unfold Whir.finP
  refine runsO_bind' (layFin_eq _ _ _ _ _ _ _ _ _ _ _) (runsO_roundsP M hg ℓ a) fun rs hrs ↦ ?_
  refine runsO_bind' rfl (runsO_readFs M Fv.nf (a + 27 * ℓ)) fun s hs ↦ ?_
  refine runsO_bind' rfl (runsO_sep M (a + 27 * ℓ + 2 * Fv.nf)) fun _ _ ↦ ?_
  refine runsO_bind' rfl (runsO_ground M hgq Fv.kq (a + 27 * ℓ + 2 * Fv.nf + 9)) fun qv hqv ↦ ?_
  refine runsO_bind' rfl (runsO_query M i _ _) fun rows hrows ↦ ?_
  have hlen:rs.length=ℓ:=by rw [← hrs.length_eq]; simp [roundsCells]
  have hsv:((List.range Fv.nf).map fun j ↦ ld2 (a + 27 * ℓ + 2 * j)).map (ev2 M)=s:=by
    rw [hs,List.map_map]
    rfl
  have hgv:Whir.fPos Fv qv=Fv.pos (fun j ↦ ev2 M (ansAt (a + 27 * ℓ + 2 * Fv.nf + 9) j)):=by
    unfold Whir.fPos
    congr 1
    funext j
    show qv.getD j 0=_
    exact ground_ans hqv (j:=j) (by omega)
  have hpp:posOf M ps=List.ofFn fun k ↦ (Whir.fPos Fv qv k:ℕ):=by rw [hps,hgv]
  have hf1:=hfs rs hrs (Whir.fPos Fv qv) hpp
  have hf2:=hes (Whir.fPos Fv qv) hpp
  have hcond : ∀ k,fv rs (Whir.fPos Fv qv) rows k =
      (Fv.fpoly s Whir.lane0).eval (Fv.dom (Whir.fPos Fv qv k)):=by
    have hl1:fs.length=es.length:=by
      have a1:=congrArg List.length hf1
      have a2:=congrArg List.length hf2
      simp only [List.length_map,List.length_ofFn] at a1 a2
      omega
    have h:=hEq hl1
    rw [hf1,hf2,hsv] at h
    have h':=List.ofFn_injective h
    intro k
    rw [hrows]
    exact congrFun h' k
  rw [if_pos hcond]
  unfold Whir.chkE
  refine runsO_mono (hsr _ _ [] _) fun b hb hP hσ ↦ ?_
  have hσ':Whir.foldsC ℓ rs σ=ev2 M σf:=by rw [hσf rs hrs,hlen,hσ]
  rw [hb hσ',List.nil_append,decide_eq_true_iff,← hwv hP rs hrs hlen]
  have hm:Whir.mleL (Whir.msgOf κ s) (sr.1.map (ev2 M))=ev2 M mv:=by
    rw [hmv,← hsv]
    rfl
  rw [hm]
  have h0:ev2 M wv * ev2 M mv + ev2 M sr.2=0:=by
    rw [← ev2_mul he,ev2_of_zero hE]
  linear_combination h0 - ev2 M sr.2 * two_E2
end Lvm6.QC
end

-- Lvm6QCFinW.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
variable {c:Ctx} {M:Mem}
noncomputable def foldsT:List E2→(List E2→E2)→(List E2→E2)
  | [],Φ => Φ
  | α :: as,Φ => foldsT as (Whir.foldTab Φ α)
theorem wFolds_snd : ∀ (j:ℕ) (rs:List (Whir.Rnd E2)) (w:Whir.WtE.Wt (0 + j)),
    rs.length=j→(Whir.wFolds (m:=0) Whir.WtE j rs w).2=foldsT (rs.map (·.α)) w.2
  | 0,[],_,_ => rfl
  | 0,_ :: _,_,h => absurd h (by simp)
  | _ + 1,[],_,h => absurd h (by simp)
  | j + 1,r :: rs,w,h => wFolds_snd j rs (Whir.WtE.wFold w r.α) (by simpa using h)
theorem foldsT_MA : ∀ (as:List E2) (Φ:List E2→E2) (n:ℕ),Whir.MA (as.length + n) Φ →
    ∀ y,foldsT as Φ y=Φ (as ++ y)
  | [],_,_,_,_ => rfl
  | α :: as,Φ,n,h,y => by
    have h':Whir.MA (as.length + n + 1) Φ:=by
      rwa [show as.length + n + 1=(α :: as).length + n by simp only [List.length_cons]; omega]
    show foldsT as (Whir.foldTab Φ α) y=Φ (α :: (as ++ y))
    rw [foldsT_MA as _ n (Whir.MA.fold h' α) y]
    exact (h'.1 α (as ++ y)).symm
theorem rndsRep_alpha {rc:List RndC} {rs:List (Whir.Rnd E2)} (h:RndsRep M rc rs) :
    (rc.map (·.α)).map (ev2 M)=rs.map (·.α):=by
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.map_cons,ih]
    rw [h1.2.2.2.2.1]
def prodFG (z one:C2):(ℕ→C2→BM C2)→ℕ→List C2→BM C2
  | _,0,_ => pure one
  | fac,n + 1,y => fac 0 (y.headD z) >>= fun f ↦ prodFG z one (fun j ↦ fac (j + 1)) n y.tail >>=
      fun p ↦ g2Mul f p z
theorem hsA_prodFG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) :
    ∀ (n:ℕ) (fac:ℕ→C2→BM C2) (a:ℕ→E2→E2),
      (∀ i x,HsA c M (fac i x) fun r ↦ ev2 M r=a i (ev2 M x)) → ∀ y:List C2,
      HsA c M (prodFG z one fac n y) fun r ↦ ev2 M r=Whir.prodL a n (y.map (ev2 M))
  | 0,_,_,_,_ => hsA_pure hone
  | n + 1,fac,a,hfac,y =>
    hsA_bind (hfac 0 (y.headD z)) fun f hf ↦
      hsA_bind (hsA_prodFG hz hone n (fun j ↦ fac (j + 1)) (fun j ↦ a (j + 1))
        (fun i x ↦ hfac (i + 1) x) y.tail) fun p hp ↦
      hsA_mono (hsA_of_hs (hs_g2Mul f p z)) fun r hr ↦ by
        have e1:(y.map (ev2 M)).headD 0=ev2 M (y.headD z):=by
          cases y <;> simp [ev2_of_zero hz]
        have e2:(y.map (ev2 M)).tail=y.tail.map (ev2 M):=by cases y <;> rfl
        rw [ev2_mul hr,ev2_of_zero hz,add_zero,hf,hp]
        show _=a 0 ((y.map (ev2 M)).headD 0) * Whir.prodL (fun j ↦ a (j + 1)) n (y.map (ev2 M)).tail
        rw [e1,e2]
theorem prodL_congr : ∀ (n:ℕ) (a b:ℕ→E2→E2) (y:List E2),
    (∀ i < n,∀ X,a i X=b i X)→Whir.prodL a n y=Whir.prodL b n y
  | 0,_,_,_,_ => rfl
  | n + 1,a,b,y,h => by
    show a 0 _ * _=b 0 _ * _
    rw [h 0 (by omega),prodL_congr n _ _ _ fun i hi X ↦ h (i + 1) (by omega) X]
def eqFac (z one:C2) (zs:List C2) (i:ℕ) (x:C2):BM C2 :=
  g2Add (zs.getD i z) x >>= fun s ↦ g2Add one s
theorem hs_eqFac {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) (zs:List C2) (i:ℕ)
    (x:C2):Hs c M (eqFac z one zs i x) fun r ↦
      ev2 M r=1 + ((zs.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Add _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr,ev2_add hs,hone,ev2_getD (ev2_of_zero hz)]
def colFac (z one:C2) (ws:List C2) (i:ℕ) (x:C2):BM C2 :=
  g2Mul x (ws.getD i z) x >>= fun t ↦ g2Add one t
theorem hs_colFac {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) (ws:List C2) (i:ℕ)
    (x:C2):Hs c M (colFac z one ws i x) fun r ↦
      ev2 M r=1 + (ev2 M x * (ws.map (ev2 M)).getD i 0 + ev2 M x) :=
  hs_bind (hs_g2Mul _ _ _) fun s hs ↦ hs_mono (hs_g2Add _ _) fun r hr ↦ by
    rw [ev2_add hr,ev2_mul hs,hone,ev2_getD (ev2_of_zero hz)]
theorem eqL_eq {ν:ℕ} (zv:Fin ν→E2) (zl:List E2) (hz:zl=List.ofFn zv) (y:List E2) :
    Whir.eqL zv y=Whir.prodL (fun i X ↦ 1 + (zl.getD i 0 + X)) ν y:=by
  refine prodL_congr ν _ _ y fun i hi X ↦ ?_
  rw [dif_pos hi,hz,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn]
  linear_combination (zv ⟨i,hi⟩ * X - X - zv ⟨i,hi⟩) * two_E2
theorem colL_eq (κ x:ℕ) (wl:List E2)
    (hw:wl=(List.range κ).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits x)))
    (y:List E2) :
    Whir.colL κ x y=Whir.prodL (fun i X ↦ 1 + (X * wl.getD i 0 + X)) κ y:=by
  refine prodL_congr κ _ _ y fun i hi X ↦ ?_
  rw [hw,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]
  linear_combination (-X) * two_E2
noncomputable def colsV (lam:E2) (col:ℕ→E2):List ℕ→ℕ→E2
  | [],_ => 0
  | x :: xs,m => lam ^ (m + 2) * col x + colsV lam col xs (m + 1)
theorem colsV_ofFn (lam:E2) (col:ℕ→E2) : ∀ (t:ℕ) (f:Fin t→ℕ) (m:ℕ),
    colsV lam col (List.ofFn f) m = ∑ k:Fin t,lam ^ (m + (k:ℕ) + 2) * col (f k)
  | 0,_,_ => by simp [colsV]
  | t + 1,f,m => by
    rw [List.ofFn_succ,colsV,colsV_ofFn lam col t,Fin.sum_univ_succ]
    have e : ∀ k:Fin t,m + 1 + (k:ℕ) + 2=m + ((k.succ:Fin (t + 1)):ℕ) + 2 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e,Fin.val_zero,Nat.add_zero]
def colsG (z one:C2) (whG:Cell→Cell→BM (List C2)) (lam:C2) (y:List C2) (ν:ℕ)
    (gate:Cell):List Cell→C2→C2→BM C2
  | [],_,acc => pure acc
  | x :: xs,pw,acc => g2Mul pw lam z >>= fun pw' ↦ whG x gate >>= fun ws ↦
      prodFG z one (colFac z one ws) ν y >>= fun cv ↦ g2Mul pw' cv acc >>= fun acc' ↦
        colsG z one whG lam y ν gate xs pw' acc'
theorem hsA_colsG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1)
    {whG:Cell→Cell→BM (List C2)} {ν:ℕ} (hwh:WhAt ν whG) {gate:Cell}
    (hg:gate.val M=1) (lam:C2) (y:List C2) : ∀ (xs:List Cell) (m:ℕ) (pw acc:C2),
      ev2 M pw=ev2 M lam ^ (m + 1) →
      HsA c M (colsG z one whG lam y ν gate xs pw acc) fun r ↦ ev2 M r=ev2 M acc +
        colsV (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [],_,_,_,_ => hsA_pure (by simp [colsV])
  | x :: xs,m,pw,acc,hpw =>
    hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hwh c M x gate hg) fun ws hws ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsG hz hone hwh hg lam y xs (m + 1) pw' acc' (by
        rw [ev2_mul hpw',ev2_of_zero hz,add_zero,hpw]
        ring)) fun r hr ↦ by
        have hp1:ev2 M pw'=ev2 M lam ^ (m + 2):=by
          rw [ev2_mul hpw',ev2_of_zero hz,add_zero,hpw]
          ring
        rw [hr,ev2_mul hacc',hp1,hcv,← colL_eq ν _ _ hws]
        simp only [List.map_cons,colsV]
        ring
def glueG (wGp:List RndC→List C2→Cell→BM C2) (whG:Cell→Cell→BM (List C2))
    (rcP:List RndC) (oc:TailOutC) (rc:List RndC) (τ:List C2) (gate:Cell):BM C2 :=
  let y:=rc.map (·.α) ++ τ
  wGp rcP y gate >>= fun pv ↦
  g2Zero oc.lam >>= fun z ↦ g2Const 1 z >>= fun one ↦
  prodFG z one (eqFac z one oc.z) oc.z.length y >>= fun ev ↦
  g2Mul oc.lam ev pv >>= fun acc ↦
  colsG z one whG oc.lam y oc.z.length gate oc.ps oc.lam acc
theorem glueHar:WGlueStmt glueG:=by
  intro κ' ℓ' ko t h ℓ hκ w Pre wGp whG hwok hwp hwh rcP rs oc o hlenP c M hpre rc rs' hr' hl' τ
    hτ gate hgate
  obtain ⟨hP,hrP,hoc⟩:=hpre
  obtain ⟨_,hzs,_,hps,hlam,_⟩:=hoc
  have hν:oc.z.length=ko + 1:=by simpa using congrArg List.length hzs
  have hY:(rc.map (·.α) ++ τ).map (ev2 M)=rs'.map (·.α) ++ τ.map (ev2 M):=by
    rw [List.map_append,rndsRep_alpha hr']
  unfold glueG
  have hyl:(rc.map (·.α) ++ τ).length=w.1:=by
    have hτ':τ.length=κ':=hτ
    rw [List.length_append,List.length_map,List.Forall₂.length_eq hr',hl',hτ',hwok.1]
    omega
  refine hsA_bind (hwp c M hP rcP rs hrP hlenP _ hyl gate hgate) fun pv hpv ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero oc.lam)) fun z hz ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Const 1 z)) fun one hone ↦ ?_
  have hone':ev2 M one=1:=by
    show FE2.ringEquivE2 (one.val M)=1
    rw [hone,map_one]
  refine hsA_bind (hsA_prodFG hz hone' oc.z.length (eqFac z one oc.z)
    (fun i X ↦ 1 + ((oc.z.map (ev2 M)).getD i 0 + X)) (fun i x ↦ hsA_of_hs (hs_eqFac hz hone' oc.z i x)) _) fun ev hev ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul oc.lam ev pv)) fun acc hacc ↦ ?_
  have hwh':WhAt oc.z.length whG:=by rw [hν]; exact hwh
  refine hsA_mono (hsA_colsG hz hone' hwh' hgate oc.lam _ oc.ps 0 oc.lam acc (by simp))
    fun r hr ↦ ?_
  have hma:Whir.MA ((rs'.map (·.α)).length + κ')
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o).2:=by
    rw [List.length_map,hl']
    exact (Whir.hglue_E hκ w hwok rs o).2
  rw [wFolds_snd ℓ' rs' _ hl',foldsT_MA _ _ κ' hma,hr,ev2_mul hacc,hev,hpv,← hY]
  have hps':oc.ps.map (fun x ↦ kToNat (kv M x))=List.ofFn fun k ↦ (o.ps k:ℕ):=hps
  rw [hps',colsV_ofFn,hν,← eqL_eq o.z _ hzs,hlam]
  show _=_ + o.lam * _ + _
  simp only [Nat.zero_add]
  ring
end Lvm6.QC
end

-- Lvm6QCFinE.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
variable {c:Ctx} {M:Mem}
theorem highF_nil (κ ℓ:ℕ):Whir.highF κ ℓ []=0:=by
  simp [Whir.highF]
theorem fvE_eq_valsE (z:Bool) (h ℓ κ:ℕ) (hh:h≤64) {t:ℕ} (rs:List (Whir.Rnd E2)) :
    Whir.fvE z h ℓ hh (t:=t) rs=Whir.valsE z h ℓ κ hh rs []:=by
  funext ps rows k
  simp [Whir.fvE,Whir.valsE,highF_nil]
def fvGen (h ℓ κ:ℕ) (rc:List RndC) (ps:List Cell) (rows:List (List (Option ℕ)))
    (gate:Cell):BM (List C2) :=
  valsGen false h ℓ κ rc [] ps rows gate
theorem fvGen_ok (h ℓ κ:ℕ) (hh:h≤64) {t:ℕ} : ∀ (c:Ctx) (M:Mem) (rc:List RndC)
    (rs:List (Whir.Rnd E2)),RndsRep M rc rs →
      ValsAt (t:=t) c M (fun _ ↦ Whir.fvE false h ℓ hh rs) (fun _ ↦ fvGen h ℓ κ rc):=by
  intro c M rc rs hr hi ps rows gate hg
  refine hsA_mono (valsEHar false h ℓ κ hh t c M rc rs hr [] ps rows gate hg) fun cs hcs p hp ↦ ?_
  rw [hcs p hp,fvE_eq_valsE false h ℓ κ hh rs]
  rfl
noncomputable def fpV (κ ℓ:ℕ) (s:List E2) (a:K):E2 :=
  ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun j ↦ s.getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j a)).sum
theorem eval_novelF (j:ℕ) (a:K) :
    (Whir.novelF (F:=E2) j).eval (algebraMap K E2 a)=algebraMap K E2 (novelAt j a):=by
  show ((novel j).map (algebraMap K E2)).eval _=_
  rw [Polynomial.eval_map,Polynomial.eval₂_at_apply,eval_novel]
theorem eval_fpolyE (κ ℓ:ℕ) (s:List E2) (a:K) :
    (Whir.fpolyE κ ℓ s Whir.lane0).eval (algebraMap K E2 a)=fpV κ ℓ s a:=by
  have hm:(Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0)).eval (algebraMap K E2 a) =
      ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum:=by
    simp only [Whir.msgPolyF,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.eval_finsetSum,
      Polynomial.eval_smul,smul_eq_mul]
    rw [← sum_range_list,← Fin.sum_univ_eq_sum_range,← (bitsEquiv κ).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsEquiv_val,eval_novelF]
  have hd : ∀ j,(s.drop (2 ^ κ)).getD j 0=s.getD (2 ^ κ + j) 0:=fun j ↦ by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
  show (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + Whir.highF κ ℓ (s.drop (2 ^ κ))).eval
    (algebraMap K E2 a)=_
  rw [Polynomial.eval_add,eval_highF,hm,fpV]
  simp only [hd]
def fpN (κ ℓ:ℕ):ℕ:=max (max (κ + 1) ℓ) (2 ^ κ)
def fpPre (κ ℓ:ℕ) (gate:Cell):BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (fpN κ ℓ) >>= fun k ↦
    pure (z,one,k)
theorem hs_fpPre (κ ℓ:ℕ) (gate:Cell) :
    Hs c M (fpPre κ ℓ gate) fun e ↦ ev2 M e.1=0∧ev2 M e.2.1=1 ∧
      ConstsOK M e.1 (fpN κ ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0,ev2_one' hone,hk⟩
def fpAt (z one:C2) (k:List C2 × List C2) (ℓ κ:ℕ) (sc:List C2) (pc:Cell):BM C2 :=
  vChain z k.1 (fpN κ ℓ - 1) 0 ⟨pc,z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (fpN κ ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range (fpN κ ℓ)) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z,novs.getD j z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  g2Dot hv ((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z,novs.getD j z))
theorem hs_fpAt {z one:C2} (hz:ev2 M z=0) (hone:ev2 M one=1) (k:List C2 × List C2)
    (ℓ κ:ℕ) (hk:ConstsOK M z (fpN κ ℓ) k) (sc:List C2) (pc:Cell) :
    Hs c M (fpAt z one k ℓ κ sc pc) fun o ↦ ev2 M o=fpV κ ℓ (sc.map (ev2 M)) (kv M pc):=by
  have hzk:=kv_re_zero hz
  have hx0:ev2 M ⟨pc,z.re⟩=algebraMap K E2 (vanishingAt 0 (kv M pc)):=by
    rw [ev2_mk,hzk,vanishingAt_zero_idx]
    rfl
  have hN:κ + 1≤fpN κ ℓ∧ℓ≤fpN κ ℓ∧2 ^ κ≤fpN κ ℓ:=by
    unfold fpN
    omega
  have hn1:0 + (fpN κ ℓ - 1)≤fpN κ ℓ:=by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have:=List.mem_range.mp hi
        rw [hws i (by omega),zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < fpN κ ℓ,ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)):=fun i hi ↦ by
    rw [ev2_getDz hnws hz,getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (List.mem_range.mp hs)) fun novs hnovs ↦
    hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_mono (hs2_dot hv _) fun o ho ↦ ?_
  have hnv : ∀ j < fpN κ ℓ,ev2 M (novs.getD j z)=algebraMap K E2 (novelAt j (kv M pc)) :=
    fun j hj ↦ by rw [ev2_getDz hnovs hz,getD_range_map _ _ hj]
  have hsc : ∀ j,ev2 M (sc.getD j z)=(sc.map (ev2 M)).getD j 0:=ev2_getDz (l:=sc) rfl hz
  have e1:(((List.range ℓ).map fun j ↦ (sc.getD (2 ^ κ + j) z,novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2)=(List.range ℓ).map fun j ↦
        (sc.map (ev2 M)).getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j (kv M pc)):=by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc,hnv j (by have:=List.mem_range.mp hj; omega)]
  have e2:(((List.range (2 ^ κ)).map fun j ↦ (sc.getD j z,novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2)=(List.range (2 ^ κ)).map fun j ↦
        (sc.map (ev2 M)).getD j 0 * algebraMap K E2 (novelAt j (kv M pc)):=by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc,hnv j (by have:=List.mem_range.mp hj; omega)]
  rw [ho,hhv,hd,e1,e2,hz,zero_add,add_zero,hn κ (by omega),fpV]
  ring
def fpGen (κ ℓ:ℕ) (sc:List C2) (ps:List Cell) (gate:Cell):BM (List C2) :=
  fpPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ fpAt e.1 e.2.1 e.2.2 ℓ κ sc (ps.getD k gate)) (List.range ps.length)
theorem fpGen_ok (κ ℓ h kq t cc:ℕ) (hκ:κ < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64)
    (hc:0 < cc) (hch:cc * h≤128) (ht:t≤(kq + 1) * cc) :
    FpAt (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (fpGen κ ℓ):=by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz,hone,hk⟩:=he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV κ ℓ (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAt hz hone e.2.2 ℓ κ hk sc _) fun fs hfs p hp ↦ ?_
  have hlen:ps.length=(Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t:=by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk:k < (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht).t:=by simpa [hlen] using h1
  have hpk:kToNat (kv M ps[k])=(p ⟨k,hk⟩:ℕ):=by
    have e:=congrArg (fun l ↦ l[k]?) hp
    simp only [posOf,List.getElem?_map,List.getElem?_eq_getElem (by omega:k < ps.length),
      List.getElem?_ofFn,Option.map_some] at e
    simp only [hk,↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega:k < ps.length)]
  show fpV κ ℓ _ (kv M ps[k]) =
    (Whir.fpolyE κ ℓ (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k,hk⟩))
  rw [domE_apply,← hpk,ofBits_kToNat,eval_fpolyE]
def whGen (n:ℕ) (x gate:Cell):BM (List C2) :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ wConsts z n >>= fun k ↦
    vChain z k.1 (n - 1) 0 ⟨x,z.re⟩ >>= fun ws ↦
      mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range n)
theorem whGen_ok (n:ℕ):WhAt n (whGen n):=by
  intro c M x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_wConsts (ev2_zero hz0) n)
    fun k hk ↦ ?_)
  have hz:=ev2_zero (M:=M) hz0
  have hx0:ev2 M ⟨x,z.re⟩=algebraMap K E2 (vanishingAt 0 (kv M x)):=by
    rw [ev2_mk,kv_re_zero hz,vanishingAt_zero_idx]
    rfl
  refine hs_bind (hs_vChain hz k.1 n (fun i hi ↦ (hk i hi).1) (kv M x) (n - 1) 0 _ (by omega) hx0)
    fun ws hws ↦ hs_mono (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M x))) _
      fun i hi ↦ hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have:=List.mem_range.mp hi
        rw [hws i (by omega),zero_add])) fun r hr ↦ ?_
  rw [hr,ofBits_kToNat]
theorem glueHarE (κ' ℓ' ko t h ℓ:ℕ) (hκ:0 + ℓ' + κ'=ko + 1) (w:Whir.WtE.Wt (0 + ℓ))
    (Pre:Mem→Prop) (wGp:List RndC→List C2→Cell→BM C2) (hwok:Whir.wokE (ko + 1) ℓ w)
    (hwp:WAt Pre w wGp) (rcP:List RndC) (rs:List (Whir.Rnd E2)) (oc:TailOutC)
    (o:Whir.TailOut E2 ko t (2 ^ h)) (hl:rs.length=ℓ) :
    WAt (ℓ:=ℓ') (fun M ↦ Pre M∧RndsRep M rcP rs∧TailRep M oc o)
      (Whir.wGlueE κ' ℓ' ko t h (Whir.wFolds Whir.WtE ℓ rs w) o)
      (glueG wGp (whGen (ko + 1)) rcP oc) :=
  glueHar κ' ℓ' ko t h ℓ hκ w Pre wGp _ hwok hwp (whGen_ok (ko + 1)) rcP rs oc o hl
theorem finHarE (B κ ℓ h kq t cc:ℕ) (hκ:κ < 64) (hℓ:1≤ℓ) (hℓ':ℓ≤64) (hh:h≤64)
    (hc:0 < cc) (hch:cc * h≤128) (ht:t≤(kq + 1) * cc)
    (w:Whir.WtE.Wt (0 + ℓ)) (Pre:Mem→Prop) (wG:List RndC→List C2→Cell→BM C2)
    (hw:WAt Pre w wG) (hwκ:w.1=κ) (g gq gT i:ℕ) (hg:g≤64) (hgq:gq≤64) (hgT:gT≤64)
    (lev:Level) (wdI a:ℕ) (σ:E2) (σc:C2) (gate:Cell) :
    HarO gate (finGen (2 ^ κ + ℓ) t (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) wG
        g gT κ ℓ lev wdI a σc gate)
      (Whir.finP Whir.WtE Whir.chalE2 (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) g gq i ℓ
        (Whir.fvE false h ℓ hh) (Whir.chkE gT κ) w σ)
      (layFin (2 ^ κ + ℓ) kq t κ lev wdI g gq gT ℓ a)
      fun M _ out ↦ Pre M→ev2 M σc=σ→ out=true :=
  finHar (Whir.finE2 κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht) (Whir.fvE false h ℓ hh)
    (posGen B h cc kq t) (fun rc ↦ fvGen h ℓ κ rc) (fpGen κ ℓ) ℓ w Pre wG
    (posE2Har B h cc kq t hc ht hch hh) (fvGen_ok h ℓ κ hh) (fpGen_ok κ ℓ h kq t cc hκ hℓ hℓ' hh hc hch ht)
    hw g gq gT i κ hg hgq hgT hwκ lev wdI a σ σc gate
end Lvm6.QC
end
