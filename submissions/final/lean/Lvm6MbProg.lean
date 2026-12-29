import LvmM3Mid
import LvmE2VSample
import LvmE2VWireAlg
-- New for lvm6 Y1 (2026-11-22): the mini-bus at `E = GF(2^128)`: its programs, its three claims and the frozen
-- statement `MiniSpecL6` (docs/lvm6/design/MB-decision.md §6, docs/lvm6/stages/Y1-typed.md §2). Definitions only;
-- the proofs are in `Lvm6MbSample`, `Lvm6MbBus`, `Lvm6MbGkr`, `Lvm6MbFid`, `Lvm6MbLin`, `Lvm6MbMid`.



set_option autoImplicit false
namespace Lvm6.Mb
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm.M3
open scoped ENNReal
def e2SampleN (g:ℕ):ℕ→VerifierProgram (List E2)
  | 0 => pure []
  | n + 1 =>
    VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
      VerifierProgram.require (LeanVM.Protocol.Verifier.powOK g c) >>= fun _ ↦
        VerifierProgram.sampleChallenges n >>= fun cs ↦ pure ((c :: cs).map e2OfE)
abbrev gAB:ℕ:=16
abbrev gLam:ℕ:=2
/-- A GKR round: numerator 5 (leanVM's `eq × 4` lines; the proof needs 4). -/
abbrev gRd:ℕ:=3
abbrev gY:ℕ:=2
abbrev gYl:ℕ:=3
abbrev miniDepth:ℕ:=12
abbrev ClaimE:Type:=(List E2→E2) × E2
def ClaimE.Holds (μ:ℕ) (c:ClaimE) (q:Column μ):Prop :=
  ∑ x:Fin (2 ^ μ),c.1 (bitsF x.val μ) * algebraMap K E2 (q.values.getD x 0)=c.2
def eqAboveG (p:LeanVM.Protocol.Verifier.Placement) (pt:List E2):E2 :=
  eqEvalF (selPtF (p.index >>> p.variableCount) (pt.length - p.variableCount)) (pt.drop p.variableCount)
structure BClaimG where
  block:LeanVM.Protocol.Verifier.Placement
  weight:List E2→E2
  value:E2
def BClaimG.point (block:LeanVM.Protocol.Verifier.Placement) (z:List E2) (v:E2):BClaimG :=
  ⟨block,eqEvalF z,v⟩
def BClaimG.onStack (c:BClaimG):ClaimE :=
  (fun x ↦ eqAboveG c.block x * c.weight (x.take c.block.variableCount),c.value)
def sumClaimG (nu:ℕ) (parts:List (E2 × LeanVM.Protocol.Verifier.Placement × List E2)) (value:E2) :
    BClaimG :=
  ⟨⟨nu,0⟩,fun x ↦ sumF (parts.map fun p ↦ p.1 * eqAboveG p.2.1 x * eqEvalF p.2.2 (x.take p.2.1.variableCount)),
    value⟩
structure GkrStateG where
  values:List E2
  point:List E2
def gkrStepG (gy step:ℕ) (s:GkrStateG):VerifierProgram GkrStateG :=
  e2Sample gLam >>= fun lam ↦
    sumcheckE2 gRd (polyEvalF s.values lam) (2 ^ step + 1) (s.point.map some) >>= fun rf ↦
      e2Reads (2 ^ step) >>= fun c0 ↦ e2Reads (2 ^ step) >>= fun c1 ↦ e2Reads (2 ^ step) >>= fun c2 ↦
        VerifierProgram.require (rf.2=polyEvalF ([c0,c1,c2].map prodF) lam) >>= fun _ ↦
          e2SampleN gy step >>= fun y ↦ pure ⟨[c0,c1,c2].map (multilinearEvalF · y),y ++ rf.1⟩
def gkrLayersG:ℕ→GkrStateG→VerifierProgram GkrStateG
  | 0,s => pure s
  | 1,s => gkrStepG gYl 1 s
  | n + 2,s =>
    if n % 2=1 then gkrStepG gY 1 s >>= fun s' ↦ gkrLayersG (n + 1) s'
    else gkrStepG (if n=0 then gYl else gY) 2 s >>= fun s' ↦ gkrLayersG n s'
def verifyGkrGrandProductsG (μ:ℕ):VerifierProgram (E2 × List E2 × List E2) :=
  e2Read >>= fun shared ↦ e2Read >>= fun count ↦
    gkrLayersG μ ⟨[shared,shared,count],[]⟩ >>= fun s ↦ pure (count,s.point,s.values)
structure LBusG where
  alphas:List E2
  beta:E2
  point:List E2
  values:List E2
def lvmBusProgG (μ:ℕ):VerifierProgram LBusG :=
  e2SampleN gAB 5 >>= fun ab ↦ verifyGkrGrandProductsG μ >>= fun r ↦
    VerifierProgram.require (r.1≠0) >>= fun _ ↦ pure ⟨ab.take 4,ab.getD 4 0,r.2.1,r.2.2⟩
def kG (a:Lvm.FK):E2:=Lvm.FE2.toE2 (Lvm.FE2.ofK a)
structure FormG where
  terms:List (List ℕ × E2):=[]
  deriving Inhabited
def cpolyFormG (w:E2) (P:CPoly):FormG:=⟨P.map fun m ↦ (m.2,w * kG m.1)⟩
def formSumG (fs:List FormG):FormG:=⟨fs.flatMap (·.terms)⟩
def leafFormG (eqα:List E2) (β:E2) (k:Key) (cnt:CPoly):FormG :=
  formSumG ([⟨[([],β + eqα.getD 0 0 * kG k.sep)]⟩,cpolyFormG (eqα.getD 1 0) k.addr,
    cpolyFormG (eqα.getD 2 0) cnt] ++ k.val.zipIdx.map fun (P,l) ↦ cpolyFormG (eqα.getD (3 + l) 0) P)
structure VBlockG where
  tab:ℕ
  κ:ℕ
  form:FormG
def sideBlocksG (tabs:List Tab) (eqα:List E2) (β:E2):List (List VBlockG) :=
  let ts:=tabs.zipIdx
  [ts.flatMap fun (t,j) ↦
      t.reads.map (fun r ↦ ⟨j,t.τ,leafFormG eqα β r.1 [(Lvm.FK.x,[r.2])]⟩) ++
        t.seeds.map (fun s ↦ ⟨j,t.τ,leafFormG eqα β s.1 (CPoly.const 1)⟩),
   ts.flatMap fun (t,j) ↦
      t.reads.map (fun r ↦ ⟨j,t.τ,leafFormG eqα β r.1 (CPoly.var r.2)⟩) ++
        t.seeds.map (fun s ↦ ⟨j,t.τ,leafFormG eqα β s.1 (CPoly.var s.2)⟩),
   ts.flatMap fun (t,j) ↦ t.counts.map fun c ↦ ⟨j,t.τ,⟨[([c.val],1)]⟩⟩]
def stackBlocksG (bs:List VBlockG):List (VBlockG × ℕ) :=
  let sorted:=bs.mergeSort fun a b ↦ decide (b.κ≤a.κ)
  (sorted.foldl (fun (acc:List (VBlockG × ℕ) × ℕ) b ↦ (acc.1 ++ [(b,acc.2)],acc.2 + 2 ^ b.κ)) ([],0)).1
def sidesG (tabs:List Tab) (alphas:List E2) (β:E2) (ζ:List E2):List (List (VBlockG × E2)) :=
  (sideBlocksG tabs (eqKernelF alphas) β).map fun bs ↦
    (stackBlocksG bs).map fun (b,off) ↦ (b,eqAboveG ⟨b.κ,off⟩ ζ)
def bucketG (s:List (VBlockG × E2)) (j:ℕ):List (List ℕ × E2) :=
  ((s.filter fun bw ↦ bw.1.tab == j).reverse).flatMap fun bw ↦ bw.1.form.terms.map fun t ↦ (t.1,bw.2 * t.2)
structure BusResG where
  point:List E2
  forms:List (List FormG)
  totals:List E2
def busFinalG (tabs:List Tab) (alphas:List E2) (β:E2) (ζ values:List E2):BusResG :=
  let sides:=sidesG tabs alphas β ζ
  ⟨ζ,(List.range tabs.length).map (fun j ↦ sides.map fun s ↦ (⟨bucketG s j⟩:FormG)),
    (List.range 3).map fun k ↦ values.getD k 0 + 1 + sumF ((sides.getD k []).map (·.2))⟩
def busResG (tabs:List Tab) (b:LBusG):BusResG:=busFinalG tabs b.alphas b.beta b.point b.values
def cpolyLinB (P:CPoly):Bool:=P.all fun m ↦ decide (m.2.length≤1)
def mbLinB6 (tabs:List Tab):Bool :=
  tabs.all fun t ↦ t.cons.isEmpty &&
    (t.reads.map (·.1) ++ t.seeds.map (·.1)).all (fun k ↦ cpolyLinB k.addr && k.val.all cpolyLinB) &&
    t.cols.all fun c ↦ match c with
      | .com rec _ => !rec
      | .fix _ _ => true
def sideColsG (t:Tab) (s:ℕ):List ℕ :=
  let keyCols:List ℕ:=(t.reads.map (·.1) ++ t.seeds.map (·.1)).flatMap fun k ↦
    (k.addr :: k.val).flatMap fun P ↦ P.flatMap (·.2)
  let named:List ℕ :=
    if s=0 then keyCols ++ t.reads.map (·.2)
    else if s=1 then keyCols ++ t.reads.map (·.2) ++ t.seeds.map (·.2)
    else t.counts.map (·.val)
  (List.range t.w).filter fun c ↦ named.contains c
def coefG (f:FormG) (c:ℕ):E2:=sumF ((f.terms.filter fun m ↦ m.1 == [c]).map (·.2))
noncomputable def mleFixG (τ:ℕ) (f:ℕ→Lvm.FK) (pt:List E2):E2 :=
  ∑ x∈Finset.range (2 ^ τ),eqAtF pt x * kG (f x)
noncomputable def constG (t:Tab) (f:FormG) (pt:List E2):E2 :=
  sumF (f.terms.map fun m ↦ match m.1 with
    | [] => m.2
    | [c] => match t.cols[c]? with
      | some (ColSrc.fix fc _) => m.2 * mleFixG t.τ fc pt
      | _ => 0
    | _ => 0)
def formG (r:BusResG) (j s:ℕ):FormG:=(r.forms.getD j []).getD s default
def mbPartsG (tabs:List Tab) (r:BusResG) (s:ℕ) :
    List (E2 × LeanVM.Protocol.Verifier.Placement × List E2) :=
  tabs.zipIdx.flatMap fun (tj:Tab × ℕ) ↦ (sideColsG tj.1 s).filterMap fun c ↦ match tj.1.cols[c]? with
    | some (ColSrc.com _ off) => some (coefG (formG r tj.2 s) c,⟨tj.1.τ,off⟩,r.point.take tj.1.τ)
    | _ => none
noncomputable def mbValueG (tabs:List Tab) (r:BusResG) (s:ℕ):E2 :=
  r.totals.getD s 0 + sumF (tabs.zipIdx.map fun (t,j) ↦ constG t (formG r j s) (r.point.take t.τ))
noncomputable def mbClaimsG (nu:ℕ) (tabs:List Tab) (b:LBusG):List BClaimG :=
  (List.range 3).map fun s ↦ sumClaimG nu (mbPartsG tabs (busResG tabs b) s) (mbValueG tabs (busResG tabs b) s)
noncomputable def miniBusLProg6 (L:Lay) (tabs:List Tab) (μ:ℕ):VerifierProgram (List ClaimE) :=
  lvmBusProgG μ >>= fun b ↦ pure ((mbClaimsG L.nuMain tabs b).map (·.onStack))
def stackOf (L:Lay) (qm:Column L.nuMain) (qr:Column L.nuRec):Column L.μ :=
  ⟨Vector.ofFn fun x ↦ if h:x.val < 2 ^ L.nuMain then qm.values[x.val] else
    if h':x.val - 2 ^ L.nuMain < 2 ^ L.nuRec then qr.values[x.val - 2 ^ L.nuMain] else 0⟩
noncomputable def MiniSpecL6 (L:Lay) (tabs:List Tab) (hτL : ∀ t∈tabs,t.τ≤L.μ)
    (S:Set (Column L.nuMain × Column L.nuRec)) (aRm:Column L.nuMain × Column L.nuRec→Prop)
    (εmax T:ℝ≥0∞):Type :=
  Spec (miniBusLProg6 L tabs miniDepth)
    (fun h ↦ (∃ W,firstWord h=some W) ∧
      Doomed (fun _ ↦ S) (fun q ↦ M3Holds (inst L tabs hτL) () (stackOf L q.1 q.2)∧aRm q) h)
    (fun cl h ↦ cl.length=3∧Doomed (fun _ ↦ S) (fun q ↦ (∀ c∈cl,ClaimE.Holds L.nuMain c q.1)∧aRm q) h)
    εmax 0 T
def MiniSpecL6Stmt:Prop :=
  ∀ (L:Lay) (tabs:List Tab) (hτL : ∀ t∈tabs,t.τ≤L.μ) (S:Set (Column L.nuMain × Column L.nuRec))
    (aRm:Column L.nuMain × Column L.nuRec→Prop) {L₀:ℕ} {εmax T:ℝ≥0∞},
    S.Finite→S.ncard≤L₀→AllSc tabs→LayOk L tabs→KeysOk tabs→FixOk tabs→mbLinB6 tabs=true →
    (inst L tabs hτL).μBus=miniDepth→εmax < 1 →
    (L₀:ℝ≥0∞) * errG gAB (4 * 2 ^ miniDepth) + T≤εmax→(L₀:ℝ≥0∞) * errG gLam 2 + T≤εmax →
    (L₀:ℝ≥0∞) * errG gRd 5 + T≤εmax→(L₀:ℝ≥0∞) * errG gY 2 + T≤εmax →
    (L₀:ℝ≥0∞) * errG gYl 4 + T≤εmax →
    Nonempty (MiniSpecL6 L tabs hτL S aRm εmax T)
private theorem one_add_add_one' {F:Type} [Field F] [CharP F 2] (a:F):1 + (a + 1)=a:=by
  rw [add_comm a 1,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
private theorem eqEvalF_comm' {F:Type} [Field F] : ∀ (a b:List F),eqEvalF a b=eqEvalF b a:=by
  intro a b
  unfold eqEvalF
  rw [List.zipWith_comm]
  congr 2
  funext x y
  ring
private theorem eqEvalF_cons2' {F:Type} [Field F] (a b:F) (x y:List F) :
    eqEvalF (a :: x) (b :: y)=(1 + a + b) * eqEvalF x y:=by
  unfold eqEvalF
  rw [List.zipWith_cons_cons,List.foldl_cons,one_mul]
  have h : ∀ (l:List F) (c:F),l.foldl (· * ·) c=c * l.foldl (· * ·) 1:=by
    intro l
    induction l with
    | nil => simp
    | cons d l ih => intro c; rw [List.foldl_cons,List.foldl_cons,ih,ih (1 * d)]; ring
  exact h _ _
private theorem eqEvalF_bitsF' {F:Type} [Field F] [CharP F 2] :
    ∀ (u:List F) (y:ℕ),eqEvalF u (bitsF y u.length)=eqAtF u y
  | [],_ => rfl
  | r :: rs,y => by
    rw [List.length_cons,bitsF,eqEvalF_cons2',eqEvalF_bitsF' rs,eqAtF_succ]
    congr 1
    split_ifs
    · rw [add_assoc,one_add_add_one']
    · rw [add_zero]
theorem eqAboveG_eq (κ off:ℕ) (ζ:List E2) :
    eqAboveG ⟨κ,off⟩ ζ=eqAtF (ζ.drop κ) (off / 2 ^ κ):=by
  unfold eqAboveG
  simp only
  rw [selPtF_eq_bitsF,Nat.shiftRight_eq_div_pow,eqEvalF_comm',← List.length_drop,eqEvalF_bitsF']
theorem bitsF_take : ∀ (x m v:ℕ),v≤m→(bitsF x m:List E2).take v=bitsF x v
  | _,_,0,_ => by simp [bitsF]
  | x,m + 1,v + 1,h => by
    rw [bitsF,bitsF,List.take_succ_cons,bitsF_take (x / 2) m v (by omega)]
  | _,0,_ + 1,h => by omega
theorem bitsF_drop : ∀ (x m v:ℕ),v≤m→(bitsF x m:List E2).drop v=bitsF (x / 2 ^ v) (m - v)
  | x,_,0,_ => by simp
  | x,m + 1,v + 1,h => by
    rw [bitsF,List.drop_succ_cons,bitsF_drop (x / 2) m v (by omega),Nat.div_div_eq_div_mul,pow_succ',
      Nat.add_sub_add_right]
  | _,0,_ + 1,h => by omega
end Lvm6.Mb
