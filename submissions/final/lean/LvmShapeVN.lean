import LvmDecideTape
import LvmKeccakSpec
set_option autoImplicit false
namespace Lvm.Shape
open Lvm DM
abbrev sLog:ℕ:=CMain.nu20s
def regions:List (ℕ × ℕ × ℕ) :=
  ((List.range 4).map fun l ↦ (18,l * 2 ^ 20,l * 2 ^ 18)) ++
    ((List.range (2 ^ (CMain.nu20 - 21) - 1)).map fun j ↦ (20,(4 + j) * 2 ^ 20,(1 + j) * 2 ^ 20))
def zStarsF:Array FE :=
  (LeanVM.Semantics.keccakF1600 (Vector.replicate 25 0)).toArray.map fun w ↦ FE.ofK ⟨w⟩
def zStarF (l:ℕ):FE:=zStarsF.getD l 0
def relocF (x:List FE) (r:ℕ × ℕ × ℕ):List FE :=
  (x.tail ++ List.replicate sLog 0).take r.1 ++ Lvm.selectorPoint (r.2.1 >>> r.1) (CMain.nu20 - r.1)
def onStackZF (c:Lvm.StackClaim) (t:FE):Lvm.StackClaim :=
  (fun x ↦ (1 - x.headD 0) * (regions.map fun r ↦
      (⟨r.1,r.2.2⟩:Lvm.Placement).eqAbove x.tail * c.1 (relocF x r)).sum,
    c.2 - t)
def meets (b:Lvm.Placement) (r:ℕ × ℕ × ℕ):Bool :=
  decide (b.index < r.2.1 + 2 ^ r.1∧r.2.1 < b.index + 2 ^ b.variableCount)
def onStackZB (c:Lvm.BlockClaim) (t:FE):Lvm.StackClaim :=
  (fun x ↦ (1 - x.headD 0) * ((regions.filter (meets c.block)).map fun r ↦
      (⟨r.1,r.2.2⟩:Lvm.Placement).eqAbove x.tail * c.onStack.1 (relocF x r)).sum,
    c.value - t)
def InStack (b:Lvm.Placement):Prop :=
  b.variableCount≤CMain.nu20∧b.index % 2 ^ b.variableCount=0∧b.index < 2 ^ CMain.nu20
def tailDF (r:List FE) (l:ℕ):FE:=(1 - (1 - r.getD 18 0) * (1 - r.getD 19 0)) * zStarF l
def tailPtF (ρ:List FE):FE :=
  (1 - (1 - ρ.getD 18 0) * (1 - ρ.getD 19 0)) *
    ((List.range 4).map fun l ↦ Lvm.eqEval ((ρ.drop 20).take 2) (Lvm.selectorPoint l 2) * zStarF l).sum *
    Lvm.eqEval (ρ.drop 22) (Lvm.selectorPoint 0 (CMain.nu20 - 22))
def ringTailF (pt cs:List FE):FE:=(cs.zipIdx.map fun e ↦ e.1 * tailPtF (pt.map (· ^ 2 ^ e.2))).sum
def onStackZsF (s:Bool) (cs:List (Lvm.BlockClaim × FE)):List Lvm.StackClaim :=
  if s then cs.map fun e ↦ onStackZB e.1 e.2 else cs.map (·.1.onStack)
def smallP (p:Params) (pub:Pub):Bool :=
  p.logN == 20 && p.nuMain == CMain.nu20 && decide (pub.n≤2 ^ CMain.smallLogN20)
def ringSwitchC (s:List FE):DM (FE × List FE):=do
  let challenges ← samples ringStages
  pure (polyEval (s.map (phiMap · challenges)) gen,ringCoefficients challenges)
theorem ringSwitch_eqC (point s:List FE) :
    ringSwitch point s =
      ringSwitchC s >>= fun rc ↦ pure (rc.1,fun rPrime ↦ ringWeight point rPrime rc.2):=by
  simp only [ringSwitch,ringSwitchC,bind_assoc,pure_bind]
def wirePt (p:Params) (wo:WireOut):List FE:=wo.sc.1 ++ wo.sl.1 ++ selectorPoint (dSel p) (dSelBits p)
def dWireC (p:Params) (pub:Pub) (claim:KeccakClaim):DM (WireOut × List FE):=do
  let sc ← sumcheck (wireTargetF pub.s pub.n claim) 3 (List.replicate p.logN none)
  let g ← readEs 1
  require (sc.2 == msEvalF claim.point claim.mu sc.1 0 (pub.n - 1) * g.getD 0 0)
  let sl ← sumcheck (g.getD 0 0) 3 [none,none]
  let sv ← readEs kBits
  require (sl.2 == dot (slotWF claim.weights.toArray sl.1) sv)
  let rc ← ringSwitchC sv
  pure (⟨sc,g,sl,sv,(rc.1,fun rPrime ↦ ringWeight (sc.1 ++ sl.1 ++ selectorPoint (dSel p) (dSelBits p))
    rPrime rc.2)⟩,rc.2)
theorem dWire_eqC (p:Params) (pub:Pub) (claim:KeccakClaim) :
    dWire p pub claim=dWireC p pub claim >>= fun x ↦ pure x.1:=by
  simp only [dWire,dWireC,ringSwitch_eqC,bind_assoc,pure_bind]
def ringTailN (pt cs:List FE):FE :=
  (cs.foldl (fun (acc:FE × List FE) c ↦
    (acc.1 + c * tailPtF (List.replicate 18 0 ++ acc.2),acc.2.map FE.sq)) (0,pt.drop 18)).1
def tapeTails (p:Params) (t:TapeRes) (wo:WireOut) (cs:List FE) (pub:Pub):List FE :=
  ((List.range dLanes).map fun l ↦ tailDF t.r l) ++ [ringTailN (wirePt p wo) cs] ++ pub.h.map fun _ ↦ 0
def zeroTails (l:List (Com × BlockClaim)):List (Com × BlockClaim × FE):=l.map fun e ↦ (e.1,e.2,0)
def dClaimsZ (m:M3) (p:Params) (pub:Pub) (busClaims:List (Com × BlockClaim))
    (evals:List (List FE × List FE))
    (tp:TapeRes) (wo:WireOut) (cs:List FE)
    (rk vks:List FE) (ksClaims:List BlockClaim)
    (kLinkClaims:List (Com × BlockClaim)):List (Com × BlockClaim × FE) :=
  zeroTails (busClaims ++ m.tableClaims pub evals) ++
    (((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub)).map (fun e ↦ (Com.main,e.1,e.2)) ++
      zeroTails (ksClaims.map (.main,·))) ++
    zeroTails (m.ksOutputClaims rk vks ++ kLinkClaims)
def dOpenZ (p:Params) (s:Bool) (claims:List (Com × BlockClaim × FE)):DM Unit:=do
  verifyStackedOpening p.recLevels p.nuRec ((claims.filter (·.1 == .crec)).map (·.2.1.onStack)) false
    p.grind p.recOod
  verifyStackedOpening p.mainLevels p.nuMain (onStackZsF s ((claims.filter (·.1 == .main)).map (·.2)))
    false p.grind p.mainOod
theorem map_zeroTails (l:List (Com × BlockClaim)) :
    (zeroTails l).map (fun e ↦ (e.1,e.2.1))=l:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zeroTails,List.map_cons,List.map_map] at ih ⊢; rw [ih]
theorem length_tapeTails (p:Params) (tp:TapeRes) (wo:WireOut) (cs:List FE) (pub:Pub) :
    (tapeTails p tp wo cs pub).length=(tapeClaims p tp wo pub).length:=by
  simp [tapeTails,tapeClaims]
theorem dClaimsZ_fst (m:M3) (p:Params) (pub:Pub) (busClaims:List (Com × BlockClaim))
    (evals:List (List FE × List FE)) (tp:TapeRes) (wo:WireOut) (cs rk vks:List FE)
    (ksClaims:List BlockClaim) (kl:List (Com × BlockClaim)) :
    (dClaimsZ m p pub busClaims evals tp wo cs rk vks ksClaims kl).map (fun e ↦ (e.1,e.2.1)) =
      busClaims ++ m.tableClaims pub evals ++ (tapeClaims p tp wo pub ++ ksClaims).map (.main,·) ++
        m.ksOutputClaims rk vks ++ kl:=by
  have hz:List.map (fun e ↦ (e.1,e.2.1)) (List.map
      (fun e ↦ ((Com.main,e.1,e.2):Com × BlockClaim × FE))
        ((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub))) =
      (tapeClaims p tp wo pub).map (.main,·):=by
    have h:=List.map_fst_zip (l₁:=tapeClaims p tp wo pub) (l₂:=tapeTails p tp wo cs pub)
      (Nat.le_of_eq (length_tapeTails _ _ _ _ _).symm)
    calc _=List.map (fun x ↦ (Com.main,x))
          (List.map Prod.fst ((tapeClaims p tp wo pub).zip (tapeTails p tp wo cs pub))):=by
            rw [List.map_map,List.map_map]; rfl
      _=_:=by rw [h]
  unfold dClaimsZ
  simp only [List.map_append,map_zeroTails,hz,List.append_assoc]
theorem filter_fst (l:List (Com × BlockClaim × FE)) (com:Com) :
    (l.filter (·.1 == com)).map (fun e ↦ (e.1,e.2.1)) =
      (l.map (fun e ↦ (e.1,e.2.1))).filter (·.1 == com):=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h:(a.1 == com)=true
    · simp [h,ih]
    · simp [h,ih]
theorem dOpenZ_false (p:Params) (claims:List (Com × BlockClaim × FE)) :
    dOpenZ p false claims=(do
      let on (com:Com):=((claims.map (fun e ↦ (e.1,e.2.1))).filter (·.1 == com)).map (·.2.onStack)
      verifyStackedOpening p.recLevels p.nuRec (on .crec) false p.grind p.recOod
      verifyStackedOpening p.mainLevels p.nuMain (on .main) false p.grind p.mainOod):=by
  simp only [dOpenZ,onStackZsF,Bool.false_eq_true,ite_false,← filter_fst,List.map_map]
  rfl
end Lvm.Shape
