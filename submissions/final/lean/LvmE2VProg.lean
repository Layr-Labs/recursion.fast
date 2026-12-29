import LvmM3Mid
import LvmAccSpec
import LvmDecide
import LvmDecideM3Real
import LvmM3FidFix
import LvmQLinkArith
import LvmM3FidFixC
import LvmM3FidNative
import LvmKeccakCallerPhases
import LvmKeccakCallerTape
import LvmVerifierS
import LvmE2VSample
import LvmWhirSumcheck
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.TensorProduct.Free
import LvmWireSpec

-- LvmAccSpecT.lean
section
section
/-!
# `Φ` is a multilinear polynomial in `D = τ* + dk` variables
BLUEPRINT §12.2: `Φ(x, k) = F_k(x mod 2^{τ_k})` for `k < nFix`, `0` otherwise, on `{0,1}^D`
(`x` the low `τ*` bits). Its extension is `Φ̃(p, κ) = Σ_k eq(κ, k)·F̃_k(p.take τ_k)`, which is how
AC-V's executable `PhiC` computes it (one sweep of the closed forms, then a dot product with
`eqKernel κ`).
* `PhiF cs τs pt`: that evaluator over any column list (`PhiC P (M3.real P tabs) pub = PhiF
  (fixColsR …) P.tableRounds`, `phiC_real`); `phiCells`: `Φ`'s cells;
* **`phiF_eq_mle`**: when every closed form is its cells' extension and `nFix ≤ 2^dk`, `PhiF` is
  `Loop.mle` of `Φ`'s cells; **`phiE_eq_eval₂Mle`**: over `E` it is `eval₂Mle` of `Φ`'s fixed
  column (CompPoly);
* **`phiC_eq_eval₂Mle`** (BLUEPRINT §12.6 "`PhiC = eval₂Mle Φ`"): the executable `PhiC` of the real
  instance, from WP-9b's `FixOk` of the sumcheck tables;
* **`lineDeg_phiE`**: `Φ̃ ∘ line` has degree at most `D` (`lineDeg_mle`).
-/
namespace Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval Finset
open Lvm.Loop (mle eqW)
open Lvm.M3 (FixCol fixColsR fixValsR sumcheckTabs Tab ColSrc FixOk fixedColumn)
open LeanVM.Protocol.EndToEnd.Front (vecOf)
open LeanVM.Protocol.KeccakGkr (eqAt eqAt_cons eqKernel_length eqKernel_getD)
theorem foldl_add_sum (l:List FE) (a:FE):l.foldl (· + ·) a=a + l.sum:=Lvm.M3.foldl_add_acc l a
theorem dot_eq_sum_fe : ∀ (l r:List FE),r.length≤l.length →
    Lvm.dot l r = ∑ j∈range r.length,l.getD j 0 * r.getD j 0
  | _,[],_ => by simp [Lvm.dot]
  | [],_ :: _,h => by simp at h
  | x :: l,y :: r,h => by
    have ih:=dot_eq_sum_fe l r (by simpa using h)
    simp only [Lvm.dot,List.zipWith_cons_cons,List.foldl_cons,zero_add,foldl_add_sum] at ih ⊢
    rw [ih,List.length_cons,Finset.sum_range_succ']
    simp [add_comm]
theorem dot_eqKernel_fe (κ v:List FE) (hv:v.length≤2 ^ κ.length) :
    Lvm.dot (Lvm.eqKernel κ) v = ∑ j∈range v.length,eqW κ j * v.getD j 0:=by
  rw [dot_eq_sum_fe _ _ (by rw [Lvm.Q1.eqKernel_length_lk]; exact hv)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Lvm.Q1.eqKernel_getD κ (lt_of_lt_of_le (mem_range.mp hj) hv)]
def PhiF (cs:List FixCol) (τs:ℕ) (pt:List FE):FE :=
  Lvm.dot (Lvm.eqKernel (pt.drop τs)) (cs.map fun c ↦ c.ev ((pt.take τs).take c.τ))
def phiCells (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs:ℕ) (n:ℕ):FK :=
  match cs[n / 2 ^ τs]? with
  | some c => cell c ((n % 2 ^ τs) % 2 ^ c.τ)
  | none => 0
theorem mle_mod (r:List FE) {τ:ℕ} (hτ:τ≤r.length) (u:ℕ→FE) :
    mle r (fun x ↦ u (x % 2 ^ τ))=mle (r.take τ) u:=by
  have ht:(r.take τ).length=τ:=by simp; omega
  conv_lhs => rw [← List.take_append_drop τ r]
  rw [Lvm.Loop.mle_split,ht]
  rw [Lvm.Loop.mle_congr (r.drop τ) (w:=fun _ ↦ mle (r.take τ) u) fun y _ ↦
    Lvm.Loop.mle_congr _ fun x hx ↦ by
      rw [ht] at hx
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]]
  exact Lvm.Loop.mle_const _ _
theorem phiF_eq_mle (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs dk:ℕ)
    (hτ : ∀ c∈cs,c.τ≤τs)
    (hev : ∀ c∈cs,∀ r:List FE,r.length=c.τ→c.ev r=mle r fun x ↦ FE.ofK (cell c x))
    (hn:cs.length≤2 ^ dk) (pt:List FE) (hpt:pt.length=τs + dk) :
    PhiF cs τs pt=mle pt fun n ↦ FE.ofK (phiCells cs cell τs n):=by
  have hp:(pt.take τs).length=τs:=by simp; omega
  have hk:(pt.drop τs).length=dk:=by simp; omega
  conv_rhs => rw [← List.take_append_drop τs pt]
  rw [Lvm.Loop.mle_split,hp,PhiF,dot_eqKernel_fe _ _ (by simpa [hk] using hn)]
  rw [Lvm.Loop.mle_congr (pt.drop τs) (w:=fun y ↦ if h:y < cs.length then
      (cs[y]'h).ev ((pt.take τs).take (cs[y]'h).τ) else 0) fun y hy ↦ ?_,
    Lvm.Loop.mle_eq_sum,hk]
  · rw [← Finset.sum_range_add_sum_Ico _ (show cs.length≤2 ^ dk from hn)]
    rw [Finset.sum_eq_zero (s:=Ico cs.length (2 ^ dk)) fun y hy ↦ by
      rw [dif_neg (by have:=(mem_Ico.mp hy).1; omega),mul_zero],add_zero,List.length_map]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy':=mem_range.mp hy
    rw [dif_pos hy',List.getD_eq_getElem _ _ (by simpa using hy'),List.getElem_map]
  · have hdiv : ∀ x < 2 ^ τs,(x + 2 ^ τs * y) / 2 ^ τs=y:=fun x hx ↦ by
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]
    have hmod : ∀ x < 2 ^ τs,(x + 2 ^ τs * y) % 2 ^ τs=x:=fun x hx ↦ by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    split_ifs with hyc
    · have hc:=List.getElem_mem hyc
      rw [Lvm.Loop.mle_congr (pt.take τs) (w:=fun x ↦ FE.ofK (cell cs[y] (x % 2 ^ cs[y].τ)))
        fun x hx ↦ by
          rw [hp] at hx
          simp only [phiCells,hdiv x hx,hmod x hx,List.getElem?_eq_getElem hyc]]
      have hm:=mle_mod (pt.take τs) (τ:=cs[y].τ) (by rw [hp]; exact hτ _ hc)
        (fun x ↦ FE.ofK (cell cs[y] x))
      rw [hm,hev _ hc _ (by simp; have:=hτ _ hc; omega)]
    · rw [Lvm.Loop.mle_congr (pt.take τs) (w:=fun _ ↦ 0) fun x hx ↦ by
          rw [hp] at hx
          simp only [phiCells,hdiv x hx,List.getElem?_eq_none (show cs.length≤y by omega),
            Lvm.M3.ofK_zero']]
      exact Lvm.Loop.mle_const _ _
def phiCol (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs dk:ℕ):Column (τs + dk) :=
  fixedColumn (τs + dk) (phiCells cs cell τs)
def phiE (cs:List FixCol) (τs:ℕ) (pt:List E):E :=
  FE.toExt3 (PhiF cs τs (pt.map FE.ofExt3))
/-- **`Φ̃` over `E` is `eval₂Mle` of `Φ`'s column** (CompPoly's multilinear extension). -/
theorem phiE_eq_eval₂Mle (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs dk:ℕ)
    (hτ : ∀ c∈cs,c.τ≤τs)
    (hev : ∀ c∈cs,∀ r:List FE,r.length=c.τ→c.ev r=mle r fun x ↦ FE.ofK (cell c x))
    (hn:cs.length≤2 ^ dk) (pt:List E) (hpt:pt.length=τs + dk) :
    phiE cs τs pt=eval₂Mle (phiCol cs cell τs dk).values (algebraMap K E) (vecOf (τs + dk) pt):=by
  rw [phiE,phiF_eq_mle cs cell τs dk hτ hev hn _ (by simpa using hpt),phiCol,
    ← Lvm.M3.toExt3_mle_fixed,LeanVM.Protocol.EndToEnd.Front.toList_vecOf _ hpt]
theorem lineDeg_phiE (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs dk:ℕ)
    (hτ : ∀ c∈cs,c.τ≤τs)
    (hev : ∀ c∈cs,∀ r:List FE,r.length=c.τ→c.ev r=mle r fun x ↦ FE.ofK (cell c x))
    (hn:cs.length≤2 ^ dk) (a b:List E) (ha:a.length=τs + dk) (hb:b.length=τs + dk) :
    ∃ g:Polynomial E,g.natDegree≤τs + dk ∧ ∀ t,g.eval t=phiE cs τs (line a b t):=by
  obtain ⟨g,hg,hgv⟩:=lineDeg_mle (phiCol cs cell τs dk) a b ha hb
  refine ⟨g,hg,fun t ↦ ?_⟩
  rw [hgv,phiE_eq_eval₂Mle cs cell τs dk hτ hev hn _ (by rw [length_line,ha,hb,min_self])]
def cellOf (T:List Tab) (c:FixCol):ℕ→FK :=
  match T[c.tab]?.bind fun t ↦ t.cols[c.col]? with
  | some (.fix f _) => f
  | _ => fun _ ↦ 0
theorem mem_fixColsR {T:List Tab} {pubTab:ℕ} {c:FixCol} (hc:c∈fixColsR T pubTab) :
    ∃ t∈T,t.τ=c.τ∧ColSrc.fix (cellOf T c) c.ev∈t.cols:=by
  unfold fixColsR at hc
  obtain ⟨⟨t,j⟩,htj,hc⟩:=List.mem_flatMap.mp hc
  obtain ⟨⟨src,i⟩,hsi,hc⟩:=List.mem_filterMap.mp hc
  have ht:T[j]? = some t:=List.mem_zipIdx_iff_getElem?.mp htj
  have hs:t.cols[i]? = some src:=List.mem_zipIdx_iff_getElem?.mp hsi
  cases src with
  | com _ _ => simp at hc
  | fix f e =>
    simp only at hc
    split_ifs at hc
    obtain rfl:=Option.some.inj hc
    refine ⟨t,List.mem_of_getElem? ht,rfl,?_⟩
    have hcell:cellOf T ⟨j,t.τ,i,e⟩=f:=by simp [cellOf,ht,hs]
    rw [hcell]
    exact List.mem_of_getElem? hs
theorem fixCols_ev {T:List Tab} (pubTab:ℕ) (hfix:FixOk T) :
    ∀ c∈fixColsR T pubTab,∀ r:List FE,r.length=c.τ →
      c.ev r=mle r fun x ↦ FE.ofK (cellOf T c x):=by
  intro c hc r hr
  obtain ⟨t,ht,hτ,hm⟩:=mem_fixColsR hc
  exact hfix t ht _ _ hm r (hτ ▸ hr)
theorem fixCols_τ {T:List Tab} (pubTab τs:ℕ) (hτ : ∀ t∈T,t.τ≤τs) :
    ∀ c∈fixColsR T pubTab,c.τ≤τs:=by
  intro c hc
  obtain ⟨t,ht,he,-⟩:=mem_fixColsR hc
  exact he ▸ hτ t ht
theorem phiC_real (P:Params) (tabs:Pub→List Tab) (pub:Pub) (pt:List FE) :
    PhiC P (M3.real P tabs) pub pt=PhiF (fixColsR (sumcheckTabs (tabs pub)) P.pubTab) P.tableRounds pt :=
  rfl
theorem phiC_eq_eval₂Mle (P:Params) (tabs:Pub→List Tab) (pub:Pub)
    (hfix:FixOk (sumcheckTabs (tabs pub)))
    (hτ : ∀ t∈sumcheckTabs (tabs pub),t.τ≤P.tableRounds)
    (hn:(fixColsR (sumcheckTabs (tabs pub)) P.pubTab).length≤2 ^ P.accLog)
    (pt:List E) (hpt:pt.length=P.tableRounds + P.accLog) :
    FE.toExt3 (PhiC P (M3.real P tabs) pub (pt.map FE.ofExt3)) =
      eval₂Mle (phiCol (fixColsR (sumcheckTabs (tabs pub)) P.pubTab)
        (cellOf (sumcheckTabs (tabs pub))) P.tableRounds P.accLog).values (algebraMap K E)
        (vecOf _ pt) :=
  phiE_eq_eval₂Mle _ _ _ _ (fixCols_τ _ _ hτ) (fixCols_ev _ hfix) hn pt hpt
theorem dot_eq_sum_e : ∀ (l r:List E),r.length≤l.length →
    Verifier.dot l r = ∑ j∈range r.length,l.getD j 0 * r.getD j 0
  | _,[],_ => by simp [Verifier.dot]
  | [],_ :: _,h => by simp at h
  | x :: l,y :: r,h => by
    have ih:=dot_eq_sum_e l r (by simpa using h)
    have hf : ∀ (m:List E) (a:E),m.foldl (· + ·) a=a + m.sum:=fun m ↦ by
      induction m with
      | nil => intro a; simp
      | cons z m ihm => intro a; rw [List.foldl_cons,ihm,List.sum_cons]; ring
    simp only [Verifier.dot,List.zipWith_cons_cons,zero_add,hf,List.sum_cons] at ih ⊢
    rw [ih,List.length_cons,Finset.sum_range_succ']
    simp [add_comm]
theorem dot_eqKernel_e (κ v:List E) (hv:v.length≤2 ^ κ.length) :
    Verifier.dot (Verifier.eqKernel κ) v = ∑ j∈range v.length,eqAt κ j * v.getD j 0:=by
  rw [dot_eq_sum_e _ _ (by rw [eqKernel_length]; exact hv)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eqKernel_getD,if_pos (lt_of_lt_of_le (mem_range.mp hj) hv)]
theorem toExt3_sum (s:Finset ℕ) (f:ℕ→FE) :
    FE.toExt3 (∑ k∈s,f k) = ∑ k∈s,FE.toExt3 (f k) :=
  map_sum FE.ringEquivExt3 f s
theorem toExt3_eqW : ∀ (l:List E) (w:ℕ),FE.toExt3 (eqW (l.map FE.ofExt3) w)=eqAt l w
  | [],_ => by simp [eqW]
  | r :: l,w => by
    simp only [List.map_cons,eqW,eqAt_cons,FE.toExt3_mul,toExt3_eqW l]
    split_ifs
    · simp
    · rw [FE.toExt3_sub,FE.toExt3_one,FE.toExt3_ofExt3,CharTwo.sub_eq_add]
def deltaOf (cs:List FixCol) (vs r:List E) (w:ℕ):E :=
  if h:w < cs.length then
    vs.getD w 0 - FE.toExt3 ((cs[w]'h).ev ((r.map FE.ofExt3).take (cs[w]'h).τ))
  else 0
theorem accHyp_phi (cs:List FixCol) (cell:FixCol→ℕ→FK) (τs dk:ℕ)
    (hτ : ∀ c∈cs,c.τ≤τs)
    (hev : ∀ c∈cs,∀ r:List FE,r.length=c.τ→c.ev r=mle r fun x ↦ FE.ofK (cell c x))
    (hn:cs.length≤2 ^ dk) (a r vs:List E) (ha:a.length=τs + dk) (hr:r.length=τs)
    (hvs:vs.length=cs.length) :
    AccHyp dk (τs + dk) a (fun κ ↦ Verifier.dot (Verifier.eqKernel κ) vs) (fun κ ↦ r ++ κ)
      (phiE cs τs) (deltaOf cs vs r) where
  line_deg κ hκ:=lineDeg_phiE cs cell τs dk hτ hev hn a _ ha (by simp [hr,hκ])
  at0 κ hκ:=line_zero _ _ (by simp [ha,hr,hκ])
  at1 κ hκ:=line_one _ _ (by simp [ha,hr,hκ])
  fold κ hκ:=by
    have hl:((r ++ κ).map FE.ofExt3).take τs=r.map FE.ofExt3:=by
      rw [List.map_append,List.take_append_of_le_length (by simp [hr]),List.take_of_length_le
        (by simp [hr])]
    have hd:((r ++ κ).map FE.ofExt3).drop τs=κ.map FE.ofExt3:=by
      rw [List.map_append,List.drop_append_of_le_length (by simp [hr]),List.drop_of_length_le
        (by simp [hr]),List.nil_append]
    rw [phiE,PhiF,hl,hd,dot_eqKernel_fe _ _ (by simpa [hκ] using hn),toExt3_sum,
      dot_eqKernel_e _ _ (by rw [hvs,hκ]; exact hn),List.length_map,hvs,← Finset.sum_sub_distrib,
      ← Finset.sum_range_add_sum_Ico _ hn,
      Finset.sum_eq_zero (s:=Ico cs.length (2 ^ dk)) fun w hw ↦ by
        rw [deltaOf,dif_neg (by have:=(mem_Ico.mp hw).1; omega),mul_zero],add_zero]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw':=mem_range.mp hw
    rw [FE.toExt3_mul,toExt3_eqW,deltaOf,dif_pos hw',mul_sub,
      List.getD_eq_getElem (cs.map _) _ (by simpa using hw'),List.getElem_map]
end Lvm.Acc
end
section
-- new for lvm (AC-S): what the table phase returns, for phase 3b's claim lookups. Adapted from
-- WP-16b's `retOK_tableTermsClaims`/`retOK_tableSumcheckClaims` (lvm/CERT `LvmCertSMid3Tab`), with
-- the sumcheck point kept and the columns' order tracked; WP-9b's `base_eq` (`LvmM3FidFixC`).
namespace Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open Lvm.M3 (Tab vTable vTables vLayout busResV lvmBusTableProg)
def bnd (T:List Tab) (k:ℕ):ℕ:=globalColumnCount + ((T.map (·.w)).take k).sum
theorem bnd_succ (T:List Tab) {k:ℕ} (hk:k < T.length) :
    bnd T (k + 1)=bnd T k + T[k].w:=by
  rw [bnd,bnd,List.sum_take_succ _ _ (by simpa using hk),List.getElem_map]; ring
theorem base_bnd (T:List Tab) {k:ℕ} (hk:k < T.length) :
    (globalColumnBases (vTables T)).getD k 0=bnd T k:=Lvm.M3.base_eq T hk
def ClaimOf (T:List Tab) (pt:List E) (c:ColumnClaim):Prop :=
  ∃ j i,∃ hj:j < T.length,i < T[j].w∧c.column=bnd T j + i∧c.point=pt.take T[j].τ
def ClaimShape (T:List Tab) (cl:List ColumnClaim):Prop :=
  (cl.map (·.column)).Pairwise (· < ·) ∧
    ∃ pt:List E,pt.length=(T.map (·.τ)).foldl max 0∧(∀ c∈cl,ClaimOf T pt c) ∧
      ((∃ t∈T,t.τ=(T.map (·.τ)).foldl max 0∧0 < t.w) → ∃ c∈cl,c.point=pt)
def RowsFrom (T:List Tab) (k:ℕ) (rows:List (Verifier.Table × ℕ × List Verifier.Form × E)):Prop :=
  ∀ m (hm:m < rows.length),∃ hk:k + m < T.length,
    rows[m].1=vTable (k + m) T[k + m]∧rows[m].2.1=T[k + m].τ
theorem rowsFrom_tail {T:List Tab} {k:ℕ} {r:Verifier.Table × ℕ × List Verifier.Form × E}
    {rows:List (Verifier.Table × ℕ × List Verifier.Form × E)} (h:RowsFrom T k (r :: rows)) :
    RowsFrom T (k + 1) rows:=fun m hm ↦ by
  obtain ⟨hk,h1,h2⟩:=h (m + 1) (by simp; omega)
  exact ⟨by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 m] using h1,
    by simpa [Nat.add_assoc,Nat.add_comm 1 m] using h2⟩
theorem pairwise_newCols (base:ℕ) (evs:List E) (pt:List E) (h:ℕ) :
    ((evs.zipIdx.map fun (x:E × ℕ) ↦ (⟨base + x.2,pt.take h,x.1⟩:ColumnClaim)).map
      (·.column)).Pairwise (· < ·):=by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map,List.length_zipIdx] at hi hj
  simp [List.getElem_map,List.getElem_zipIdx]
  omega
open LeanVM.Protocol.Compile in
/-- **The table loop's returns** (adapted from WP-16b's `retOK_tableTermsClaims`). -/
theorem retOK_terms (T:List Tab) (cp fp pt:List E) (F:Prop) :
    ∀ (rows:List (Verifier.Table × ℕ × List Verifier.Form × E)) (k cursor:ℕ) (final:E)
      (claims:List ColumnClaim),RowsFrom T k rows →
      (claims.map (·.column)).Pairwise (· < ·)→(∀ c∈claims,c.column < bnd T k∧ClaimOf T pt c) →
      (F→(∃ c∈claims,c.point=pt) ∨ ∃ m,∃ hm:m < rows.length,pt.length≤rows[m].2.1 ∧
        0 < rows[m].1.width) →
      RetOK (fun x:E × List ColumnClaim ↦ (x.2.map (·.column)).Pairwise (· < ·) ∧
          (∀ c∈x.2,ClaimOf T pt c)∧(F → ∃ c∈x.2,c.point=pt))
        (tableTermsClaims (vTables T) cp fp pt rows cursor final claims)
  | [],_,_,_,claims,_,hp,hc,hf => RetOK.ret ⟨hp,fun c h ↦ (hc c h).2,fun hF ↦ by
      rcases hf hF with hf | ⟨m,hm,-⟩
      · exact hf
      · simp at hm⟩
  | r :: rows,k,cursor,final,claims,hr,hp,hc,hf => by
    obtain ⟨hk,hr1,hr2⟩:=hr 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at hk hr1 hr2
    unfold tableTermsClaims
    refine (RetOK.readN r.1.width).bind fun evs hevs ↦ ?_
    have hw:r.1.width=T[k].w:=by rw [hr1]; simp [vTable,Table.width]
    have hop:r.1.opcode=k:=by rw [hr1]; rfl
    refine retOK_terms T cp fp pt F rows (k + 1) _ _ _ (rowsFrom_tail hr) ?_ ?_ fun hF ↦ ?_
    · rw [List.map_append,List.pairwise_append]
      refine ⟨hp,?_,?_⟩
      · rw [hop,base_bnd T hk]; exact pairwise_newCols _ _ _ _
      · intro a ha b hb
        obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp ha
        obtain ⟨d,hdm,rfl⟩:=List.mem_map.mp hb
        obtain ⟨⟨v,col⟩,-,rfl⟩:=List.mem_map.mp hdm
        have:=(hc c hcm).1
        simp only [hop,base_bnd T hk]
        omega
    · intro c hc'
      rcases List.mem_append.mp hc' with h | h
      · exact ⟨by have:=(hc c h).1; rw [bnd_succ T hk]; omega,(hc c h).2⟩
      · obtain ⟨⟨v,col⟩,hvc,rfl⟩:=List.mem_map.mp h
        have hcol:=(List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hvc)).1
        simp only at hcol
        simp only [hop,base_bnd T hk,hr2]
        refine ⟨by rw [bnd_succ T hk]; omega,k,col,hk,by omega,rfl,rfl⟩
    · rcases hf hF with ⟨c,hcm,hcp⟩ | ⟨m,hm,hle,hwp⟩
      · exact .inl ⟨c,List.mem_append_left _ hcm,hcp⟩
      · rcases m with _ | m
        · simp only [List.getElem_cons_zero] at hwp hle
          refine .inl ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨(evs.getD 0 0,0),?_,rfl⟩),?_⟩
          · rw [List.mem_zipIdx_iff_getElem?]
            have h0:0 < evs.length:=by omega
            simp [List.getElem?_eq_getElem h0,List.getD_eq_getElem _ _ h0]
          · exact List.take_of_length_le hle
        · exact .inr ⟨m,by simpa using hm,by simpa using hle,by simpa using hwp⟩
theorem length_tableWeights (hs:List ℕ) (e p:List E) :
    (Verifier.tableWeights hs e p).length=hs.length:=by
  unfold Verifier.tableWeights
  suffices h : ∀ (l:List (E × ℕ)) (w:List E),w.length=hs.length →
      (l.foldl (fun weights (x:E × ℕ) ↦ List.zipWith (fun weight height ↦ weight *
        if x.2 < height then 1 + e.getD x.2 0 + x.1 else x.1) weights hs) w).length=hs.length from
    h _ _ (by simp)
  intro l
  induction l with
  | nil => intro w hw; exact hw
  | cons x l ih => intro w hw; exact ih _ (by simp [hw])
theorem getElem_vTables' (T:List Tab) (m:ℕ) (hm:m < (vTables T).length) :
    (vTables T)[m]=vTable m (T[m]'(by simpa using hm)):=by
  simp [vTables,List.getElem_zipIdx]
open LeanVM.Protocol.Compile in
/-- The table sumcheck's returns (adapted from WP-16b's `retOK_tableSumcheckClaims`). -/
theorem retOK_tsc (T:List Tab) (forms:List (List Verifier.Form)) (cp fp eqp:List E)
    (target:E) (hforms:forms.length=T.length) :
    RetOK (fun cl:List ColumnClaim ↦ (cl.map (·.column)).Pairwise (· < ·) ∧
        ∃ pt:List E,pt.length=(T.map (·.τ)).foldl max 0∧(∀ c∈cl,ClaimOf T pt c) ∧
          ((∃ t∈T,t.τ=(T.map (·.τ)).foldl max 0∧0 < t.w) → ∃ c∈cl,c.point=pt))
      (tableSumcheckClaims (vTables T) (T.map (·.τ)) forms cp fp eqp target):=by
  unfold tableSumcheckClaims
  refine (LeanVM.Protocol.EndToEnd.Front.retOK_sumcheck 4 _ _).bind fun x hx ↦ ?_
  obtain ⟨ch,claim⟩:=x
  simp only [List.length_replicate] at hx
  let F:Prop := ∃ t∈T,t.τ=(T.map (·.τ)).foldl max 0∧0 < t.w
  refine (retOK_terms T cp fp ch.reverse F _ 0 0 0 [] (fun m hm ↦ ?_) (by simp) (by simp)
    (fun hF ↦ .inr ?_)).bind fun y hy ↦ ?_
  · simp only [List.length_zip,Lvm.M3.length_vTables,List.length_map] at hm
    have hmT:m < T.length:=by omega
    refine ⟨by omega,?_,?_⟩
    · simp only [List.getElem_zip,zero_add,getElem_vTables' T m (by simpa using hmT)]
    · simp only [List.getElem_zip,zero_add,List.getElem_map]
  · obtain ⟨t,ht,htτ,htw⟩:=hF
    obtain ⟨m,hmT,rfl⟩:=List.getElem_of_mem ht
    have hlen:m < (List.zip (vTables T) (List.zip (T.map (·.τ))
        (List.zip forms (Verifier.tableWeights (T.map (·.τ)) eqp ch.reverse)))).length:=by
      simp [length_tableWeights,hforms,hmT]
    refine ⟨m,hlen,?_,?_⟩
    · simp only [List.getElem_zip,List.getElem_map,List.length_reverse,hx,← htτ]; rfl
    · simp only [List.getElem_zip,getElem_vTables' T m (by simpa using hmT)]
      simpa [vTable,Table.width] using htw
  · obtain ⟨final,cl⟩:=y
    refine RetOK.bind_true fun _ ↦ RetOK.ret ⟨hy.1,ch.reverse,by simp [hx],hy.2.1,hy.2.2⟩
open LeanVM.Protocol.Compile in
theorem retOK_lvmBusTableProg (T:List Tab) (μ:ℕ) :
    RetOK (ClaimShape T) (lvmBusTableProg (vTables T) (vLayout T) μ (busResV T)):=by
  unfold lvmBusTableProg
  refine RetOK.bind_true fun b ↦ ?_
  unfold tablePhaseClaims
  refine RetOK.bind_true fun xi ↦ ?_
  refine (retOK_tsc T _ _ _ _ _ (by simp [Lvm.M3.busResV,Lvm.M3.busFinalV])).bind
    fun cl hcl ↦ RetOK.ret ?_
  simpa [Lvm.M3.busResV,Lvm.M3.busFinalV,ClaimShape] using hcl
end Lvm.Acc
end
section
namespace Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval
open Lvm.M3 (Tab ColSrc FixCol fixColsR sumcheckTabs vTables Lay inst colOfL FixOk pubEval)
open LeanVM.Protocol.Compile (VerifierProgram)
/-! ## The definitions (AC-N's proposal, relayed 2026-11-10) -/
def claimAt (cl:List ColumnClaim) (n:ℕ):ColumnClaim:=(cl.find? (·.column == n)).getD default
def gcol (T:List Tab) (c:FixCol):ℕ:=(globalColumnBases (vTables T)).getD c.tab 0 + c.col
def pubOkV (T:List Tab) (pubTab:ℕ) (pub:Pub) (cl:List ColumnClaim):Bool :=
  let c:=claimAt cl ((globalColumnBases (vTables T)).getD pubTab 0 + 0)
  decide (c.value=FE.toExt3 (pubEval pub.hdrLanes (c.point.map FE.ofExt3)))
def yOwnV (T:List Tab) (pubTab:ℕ) (cl:List ColumnClaim) (κ:List E):E :=
  Verifier.dot (Verifier.eqKernel κ) ((fixColsR T pubTab).map fun c ↦ (claimAt cl (gcol T c)).value)
def tablePointV (cl:List ColumnClaim):List E :=
  cl.foldl (fun r c ↦ if r.length < c.point.length then c.point else r) []
def PhiV (P:Params) (tabs:Pub→List Tab) (pub:Pub) (p:List E):E :=
  FE.toExt3 (PhiC P (M3.real P tabs) pub (p.map FE.ofExt3))
def accProgV (P:Params) (tabs:Pub→List Tab) (pub:Pub) (cl:List ColumnClaim) :
    VerifierProgram Unit :=
  let T:=sumcheckTabs (tabs pub)
  accProg P.accLog accVars (pubOkV T P.pubTab pub cl) (FE.toExt3 pub.accIn.y)
    (pub.accIn.pt.map FE.toExt3) (yOwnV T P.pubTab cl) (fun κ ↦ tablePointV cl ++ κ) (PhiV P tabs pub)
theorem phiV_eq (P:Params) (tabs:Pub→List Tab) (pub:Pub) :
    PhiV P tabs pub=phiE (fixColsR (sumcheckTabs (tabs pub)) P.pubTab) P.tableRounds:=rfl
theorem accOk_iff (P:Params) (tabs:Pub→List Tab) (pub:Pub) :
    AccOk P (M3.real P tabs) pub pub.accIn=true ↔
      PhiV P tabs pub (pub.accIn.pt.map FE.toExt3)=FE.toExt3 pub.accIn.y:=by
  have hb : ∀ x y:FE,(x == y)=true↔x=y:=fun x y ↦ ⟨Lvm.M3.FE_eq_of_beq,fun h ↦ by
    subst h; change (x.c₀ == x.c₀ && x.c₁ == x.c₁ && x.c₂ == x.c₂)=true; simp⟩
  rw [AccOk,hb,PhiV,List.map_map]
  simp only [Function.comp_def,FE.ofExt3_toExt3,List.map_id']
  exact FE.toExt3_inj.symm
theorem claimAt_eq : ∀ {cl:List ColumnClaim},(cl.map (·.column)).Pairwise (· < ·) →
    ∀ {c:ColumnClaim},c∈cl→claimAt cl c.column=c
  | [],_,_,h => by simp at h
  | d :: cl,hp,c,hc => by
    rw [List.map_cons,List.pairwise_cons] at hp
    unfold claimAt
    rw [List.find?_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have hlt:=hp.1 c.column (List.mem_map_of_mem hc)
      rw [show (d.column == c.column)=false by simp; omega]
      exact claimAt_eq hp.2 hc
theorem tablePointV_eq {cl:List ColumnClaim} {pt:List E}
    (hpre : ∀ c∈cl,∃ m,c.point=pt.take m) (hfull : ∃ c∈cl,c.point=pt) :
    tablePointV cl=pt:=by
  suffices h : ∀ (l:List ColumnClaim) (r:List E),(∀ c∈l,∃ m,c.point=pt.take m) →
      (∃ m,r=pt.take m) →
      (∃ m,l.foldl (fun r c ↦ if r.length < c.point.length then c.point else r) r=pt.take m) ∧
        (∀ c∈l,c.point.length ≤
          (l.foldl (fun r c ↦ if r.length < c.point.length then c.point else r) r).length) ∧
        r.length≤(l.foldl (fun r c ↦ if r.length < c.point.length then c.point else r) r).length by
    obtain ⟨⟨m,hm⟩,hle,-⟩:=h cl [] hpre ⟨0,by simp⟩
    obtain ⟨c,hc,hcp⟩:=hfull
    have:=hle c hc
    rw [hcp,hm] at this
    rw [tablePointV,hm]
    exact List.take_of_length_le (by simpa using this)
  intro l
  induction l with
  | nil => intro r _ hr; exact ⟨hr,by simp,le_rfl⟩
  | cons c l ih =>
    intro r hl hr
    have hc:=hl c List.mem_cons_self
    have hl':=fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨h1,h2,h3⟩:=ih c.point hl' hc
      exact ⟨h1,fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ h3) (h2 d),by omega⟩
    · obtain ⟨h1,h2,h3⟩:=ih r hl' hr
      exact ⟨h1,fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ by subst h; omega) (h2 d),h3⟩
theorem mem_fixColsR_of {T:List Tab} {pubTab j i:ℕ} {t:Tab} {f:ℕ→FK} {ev:List FE→FE}
    (ht:T[j]? = some t) (hc:t.cols[i]? = some (.fix f ev)) (hn : ¬ (j=pubTab∧i=0)) :
    (⟨j,t.τ,i,ev⟩:FixCol)∈fixColsR T pubTab:=by
  unfold fixColsR
  refine List.mem_flatMap.mpr ⟨(t,j),List.mem_zipIdx_iff_getElem?.mpr ht,?_⟩
  refine List.mem_filterMap.mpr ⟨(.fix f ev,i),List.mem_zipIdx_iff_getElem?.mpr hc,?_⟩
  simp only
  rw [ite_eq_right_iff.mpr (by simp at hn ⊢; omega)]
end Lvm.Acc
end
namespace Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr CompPoly CMlPolynomialEval
open Lvm.M3 (Tab ColSrc FixCol fixColsR sumcheckTabs vTables vLayout busResV Lay inst colOfL FixOk
  pubEval TablePostC lvmBusTableProg)
open scoped ENNReal
structure AccInst (P:Params) (T:List Tab) (pub:Pub):Prop where
  fix:FixOk T
  rounds:(T.map (·.τ)).foldl max 0=P.tableRounds
  τle : ∀ t∈T,t.τ≤P.tableRounds
  full : ∃ t∈T,t.τ=P.tableRounds∧0 < t.w
  nfix:(fixColsR T P.pubTab).length≤2 ^ P.accLog
  vars:P.tableRounds + P.accLog=accVars
  acc:pub.accIn.pt.length=accVars
  pubEv : ∀ t f e,T[P.pubTab]? = some t→t.cols[0]? = some (.fix f e) →
    ∀ r:List FE,r.length=t.τ→e r=pubEval pub.hdrLanes r
def vsOf (T:List Tab) (pubTab:ℕ) (cl:List Verifier.ColumnClaim):List E :=
  (fixColsR T pubTab).map fun c ↦ (claimAt cl (gcol T c)).value
theorem colOfL_eq (L:Lay) (T:List Tab) (hτL : ∀ t∈T,t.τ≤L.μ) (c:(inst L T hτL).ColumnId) :
    colOfL L T hτL c=(Verifier.globalColumnBases (vTables T)).getD c.1.val 0 + c.2.val:=rfl
theorem holds_of_good {L:Lay} {T:List Tab} {hτL : ∀ t∈T,t.τ≤L.μ} {P:Params} {pub:Pub}
    {cl:List Verifier.ColumnClaim} (H:AccInst P T pub) (hsh:ClaimShape T cl)
    (hok:pubOkV T P.pubTab pub cl=true)
    (hδ : ∀ w < 2 ^ P.accLog,deltaOf (fixColsR T P.pubTab) (vsOf T P.pubTab cl) (tablePointV cl) w=0)
    (c:LeanVM.Protocol.ColumnClaim (inst L T hτL)) (hd:(inst L T hτL).derived c.col≠none)
    (hc:(⟨colOfL L T hτL c.col,c.point.toList,c.value⟩:Verifier.ColumnClaim)∈cl)
    (q:Column (inst L T hτL).μ):c.Holds q:=by
  obtain ⟨⟨⟨j,hj⟩,⟨i,hi⟩⟩,pt,v⟩:=c
  have hj':j < T.length:=hj
  have htj:T.get ⟨j,hj⟩=T[j]:=rfl
  have hfo:T[j].fixedOf i≠none:=by
    intro h; apply hd
    show Option.map _ ((T.get ⟨j,hj⟩).fixedOf i)=none
    rw [htj,h]; rfl
  obtain ⟨f,ev,hcol⟩ : ∃ f ev,T[j].cols[i]? = some (.fix f ev):=by
    unfold Tab.fixedOf at hfo
    split at hfo
    · exact ⟨_,_,by assumption⟩
    · exact absurd rfl hfo
  have hcolq:(inst L T hτL).column q ⟨⟨j,hj⟩,⟨i,hi⟩⟩=Lvm.M3.fixedColumn T[j].τ f:=by
    simp [M3Instance.column,inst,Tab.fixedOf,htj,hcol]
  set n:=colOfL L T hτL ⟨⟨j,hj⟩,⟨i,hi⟩⟩ with hn
  have hca:claimAt cl n=⟨n,pt.toList,v⟩:=claimAt_eq hsh.1 hc
  obtain ⟨ptS,hptS,hof,hfull⟩:=hsh.2
  obtain ⟨j',i',hj'',hi',hcn,hpt⟩:=hof _ hc
  have hji:j=j'∧i=i':=by
    have h1:=Lvm.M3.colLoc_colOfL L T hτL ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    have h2:=Lvm.M3.colLoc_colOfL L T hτL ⟨⟨j',hj''⟩,⟨i',hi'⟩⟩
    rw [colOfL_eq,base_bnd T hj''] at h2
    simp only at hcn
    rw [← hcn] at h2
    rw [h1] at h2
    simp only [Option.some.injEq,Prod.mk.injEq] at h2
    exact ⟨h2.1,h2.2⟩
  obtain ⟨hj1,hi1⟩:=hji
  subst hj1
  subst hi1
  simp only at hpt
  have hr:tablePointV cl=ptS:=tablePointV_eq (fun d hd ↦ by
      obtain ⟨_,_,hk,-,-,hp⟩:=hof d hd; exact ⟨_,hp⟩)
    (hfull (by obtain ⟨t,ht,h1,h2⟩:=H.full; exact ⟨t,ht,by rw [h1,H.rounds],h2⟩))
  have hlen:pt.toList.length=T[j].τ:=by simp; rfl
  have hv:v=FE.toExt3 (ev (pt.toList.map FE.ofExt3)):=by
    by_cases hp:j=P.pubTab∧i=0
    · obtain ⟨hp1,hp2⟩:=hp
      have hn0:(Verifier.globalColumnBases (vTables T)).getD P.pubTab 0 + 0=n:=by
        rw [hn,colOfL_eq]; simp only [hp1,hp2]
      unfold pubOkV at hok
      simp only [decide_eq_true_eq] at hok
      rw [hn0,hca] at hok
      simp only at hok
      rw [hok,H.pubEv T[j] f ev (by rw [← hp1]; exact List.getElem?_eq_getElem hj')
        (by rw [← hp2]; exact hcol) _ (by simpa using hlen)]
    · obtain ⟨k,hk,hk'⟩:=List.mem_iff_getElem.mp
        (mem_fixColsR_of (List.getElem?_eq_getElem hj') hcol hp)
      have h0:=hδ k (lt_of_lt_of_le hk H.nfix)
      rw [deltaOf,dif_pos hk,sub_eq_zero,hk'] at h0
      rw [vsOf,List.getD_eq_getElem _ _ (by simpa using hk),List.getElem_map,hk',
        show gcol T ⟨j,T[j].τ,i,ev⟩=n from rfl,hca,hr,← List.map_take,← hpt] at h0
      exact h0
  have hmem:ColSrc.fix f ev∈T[j].cols:=List.mem_of_getElem? hcol
  have hfx:=H.fix _ (List.getElem_mem hj') f ev hmem (pt.toList.map FE.ofExt3) (by simpa using hlen)
  show eval₂Mle ((inst L T hτL).column q ⟨⟨j,hj⟩,⟨i,hi⟩⟩).values (algebraMap K E) pt=v
  rw [hcolq,hv,hfx,Lvm.M3.toExt3_mle_fixed]
  rfl
def candsA {α:Type} (cands:Word→Set α) (A:Prop):Word→Set α:=fun W ↦ {o | o∈cands W∧A}
theorem candsA_finite {α:Type} {cands:Word→Set α} (hf : ∀ W,(cands W).Finite) (A:Prop) :
    ∀ W,(candsA cands A W).Finite:=fun W ↦ (hf W).subset (Set.sep_subset (cands W) fun _ ↦ A)
theorem candsA_ncard {α:Type} {cands:Word→Set α} {L₀:ℕ} (hf : ∀ W,(cands W).Finite)
    (hc : ∀ W,(cands W).ncard≤L₀) (A:Prop) : ∀ W,(candsA cands A W).ncard≤L₀ :=
  fun W ↦ (Set.ncard_le_ncard (Set.sep_subset (cands W) fun _ ↦ A) (hf W)).trans (hc W)
def AccOkE (P:Params) (tabs:Pub→List Tab) (pub:Pub):Prop :=
  PhiV P tabs pub (pub.accIn.pt.map FE.toExt3)=FE.toExt3 pub.accIn.y
section Inst
variable (L:Lay) (P:Params) (tabs:Pub→List Tab) (pub:Pub)
  (hτL : ∀ t∈sumcheckTabs (tabs pub),t.τ≤L.μ)
theorem length_tablePointV {T:List Tab} {cl:List Verifier.ColumnClaim} (H:AccInst P T pub)
    (hs:ClaimShape T cl):(tablePointV cl).length=P.tableRounds:=by
  obtain ⟨ptS,hptS,hof,hfull⟩:=hs.2
  rw [tablePointV_eq (fun d hd ↦ by obtain ⟨_,_,hk,-,-,hp⟩:=hof d hd; exact ⟨_,hp⟩)
    (hfull (by obtain ⟨t,ht,h1,h2⟩:=H.full; exact ⟨t,ht,by rw [h1,H.rounds],h2⟩)),
    hptS,H.rounds]
theorem accHypV {cl:List Verifier.ColumnClaim} (H:AccInst P (sumcheckTabs (tabs pub)) pub)
    (hs:ClaimShape (sumcheckTabs (tabs pub)) cl) :
    AccHyp P.accLog accVars (pub.accIn.pt.map FE.toExt3) (yOwnV (sumcheckTabs (tabs pub)) P.pubTab cl)
      (fun κ ↦ tablePointV cl ++ κ) (PhiV P tabs pub)
      (deltaOf (fixColsR (sumcheckTabs (tabs pub)) P.pubTab) (vsOf (sumcheckTabs (tabs pub)) P.pubTab cl)
        (tablePointV cl)):=by
  have h:=accHyp_phi (fixColsR (sumcheckTabs (tabs pub)) P.pubTab) (cellOf (sumcheckTabs (tabs pub)))
    P.tableRounds P.accLog (fixCols_τ _ _ H.τle) (fixCols_ev _ H.fix) H.nfix
    (pub.accIn.pt.map FE.toExt3) (tablePointV cl) (vsOf (sumcheckTabs (tabs pub)) P.pubTab cl)
    (by rw [List.length_map,H.acc,H.vars]) (length_tablePointV P pub H hs) (by simp [vsOf])
  rw [H.vars] at h
  exact h
noncomputable def accSpecT (H:AccInst P (sumcheckTabs (tabs pub)) pub)
    (cands:Word→Set (∀ i,TheOracle (inst L (sumcheckTabs (tabs pub)) hτL) i))
    (cl:List Verifier.ColumnClaim) {εmax Tf:ℝ≥0∞} (hD:errE accVars≤εmax) (hTf:Tf≤εmax) :
    Spec (accProgV P tabs pub cl)
      (fun h ↦ TablePost (inst L (sumcheckTabs (tabs pub)) hτL) (candsA cands (AccOkE P tabs pub)) ()
          (colOfL L (sumcheckTabs (tabs pub)) hτL) cl h∧ClaimShape (sumcheckTabs (tabs pub)) cl)
      (fun _ h ↦ TablePostC (inst L (sumcheckTabs (tabs pub)) hτL) cands ()
        (colOfL L (sumcheckTabs (tabs pub)) hτL) cl h)
      εmax (max (P.accLog * errE 1) Tf) Tf:=by
  classical
  exact if hs:ClaimShape (sumcheckTabs (tabs pub)) cl then
    (accSpecG (accHypV P tabs pub H hs)
        (TablePostC (inst L (sumcheckTabs (tabs pub)) hτL) cands () (colOfL L (sumcheckTabs (tabs pub)) hτL) cl)
        (fun _ l _ ⟨W,tout,hW,rest⟩ ↦ ⟨W,tout,firstWord_append hW l,rest⟩) hD hTf).mono
      (fun h ⟨hp,_⟩ ↦ by
        by_cases hg:AccGood P.accLog (pubOkV (sumcheckTabs (tabs pub)) P.pubTab pub cl)
            (FE.toExt3 pub.accIn.y) (pub.accIn.pt.map FE.toExt3) (PhiV P tabs pub)
            (deltaOf (fixColsR (sumcheckTabs (tabs pub)) P.pubTab)
              (vsOf (sumcheckTabs (tabs pub)) P.pubTab cl) (tablePointV cl))
        · refine .inr ?_
          obtain ⟨W,tout,hW,hDm,h1,hcl,hout⟩:=hp
          refine ⟨W,tout,hW,fun o ho ⟨hc,hpub,haux⟩ ↦ hDm o ⟨ho,hg.2.1⟩
            ⟨fun c hcm ↦ ?_,hpub,haux⟩,h1,hcl,hout⟩
          by_cases hd:(inst L (sumcheckTabs (tabs pub)) hτL).derived c.col=none
          · exact hc c hcm hd
          · exact holds_of_good H hs hg.1 hg.2.2 c hd (hcl c hcm) _
        · exact .inl hg)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Inst
def lbusTableAccProg (P:Params) (tabs:Pub→List Tab) (pub:Pub) (μ:ℕ) :
    VerifierProgram (List Verifier.ColumnClaim) :=
  (lvmBusTableProg (vTables (sumcheckTabs (tabs pub))) (vLayout (sumcheckTabs (tabs pub))) μ
      (busResV (sumcheckTabs (tabs pub)))).bind fun cl ↦
    (accProgV P tabs pub cl).bind fun _ ↦ VerifierProgram.ret cl
section Phase
variable (L:Lay) (P:Params) (tabs:Pub→List Tab) (pub:Pub)
  (hτL : ∀ t∈sumcheckTabs (tabs pub),t.τ≤L.μ) (hsc:Lvm.M3.AllSc (sumcheckTabs (tabs pub)))
  (cands:Word→Set (∀ i,TheOracle (inst L (sumcheckTabs (tabs pub)) hτL) i)) {εmax:ℝ≥0∞}
noncomputable def lbusTableAccSpec (H:AccInst P (sumcheckTabs (tabs pub)) pub)
    (hkey:Lvm.M3.KeysOk (sumcheckTabs (tabs pub))) (hw : ∀ t∈sumcheckTabs (tabs pub),0 < t.w)
    {L₀:ℕ} (hfin : ∀ W,(cands W).Finite) (hcard : ∀ W,(cands W).ncard≤L₀)
    (hμ:(inst L (sumcheckTabs (tabs pub)) hτL).μBus≠0)
    (hab:abError (inst L (sumcheckTabs (tabs pub)) hτL) L₀ < 1)
    (he4:roundError L₀ 4≤εmax) (hT:interpLead L₀ 2 (lambdaError L₀)≤εmax)
    (hlam:lambdaError L₀ + 0≤εmax) {T:ℝ≥0∞} (he3:roundError L₀ 3 + max (P.accLog * errE 1) T≤εmax)
    (hTa:max (P.accLog * errE 1) T≤εmax)
    (hxi:xiError (inst L (sumcheckTabs (tabs pub)) hτL) L₀ +
      sumcheckLead (List.replicate ((vLayout (sumcheckTabs (tabs pub))).tableLogHeights.foldl max 0) none)
        (max (P.accLog * errE 1) T)≤εmax)
    (hD:errE accVars≤εmax) (hTf:T≤εmax) :
    Spec (lbusTableAccProg P tabs pub (inst L (sumcheckTabs (tabs pub)) hτL).μBus)
      (HDoom (candsA cands (AccOkE P tabs pub)) (Seam.commit (inst L (sumcheckTabs (tabs pub)) hτL)) ())
      (TablePostC (inst L (sumcheckTabs (tabs pub)) hτL) cands () (colOfL L (sumcheckTabs (tabs pub)) hτL))
      εmax (abError (inst L (sumcheckTabs (tabs pub)) hτL) L₀ + 0) T :=
  (Lvm.KG.specWithRet (Lvm.M3.lbusTableSpec L (sumcheckTabs (tabs pub)) hτL hsc
      (candsA cands (AccOkE P tabs pub)) hkey hw (candsA_finite hfin _) (candsA_ncard hfin hcard _) hμ hab
      he4 hT hlam he3 hTa hxi) (retOK_lvmBusTableProg (sumcheckTabs (tabs pub)) _)).bind fun cl ↦
    ((accSpecT L P tabs pub hτL H cands cl hD hTf).mono (fun _ ⟨hs,hp⟩ ↦ ⟨hp,hs⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun _ ↦
      Spec.ret (Post:=TablePostC (inst L (sumcheckTabs (tabs pub)) hτL) cands ()
        (colOfL L (sumcheckTabs (tabs pub)) hτL)) cl
end Phase
end Lvm.Acc
end

-- LvmVEqMid.lean
section
set_option autoImplicit false
namespace Lvm.VEq
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm.KG
abbrev VPlacement:Type:=LeanVM.Protocol.Verifier.Placement
abbrev VStackClaim:Type:=LeanVM.Protocol.Verifier.StackClaim
def sigOfX (x:List UInt8):ByteArray:=⟨(List.replicate (headerAt 8) 0 ++ x).toArray⟩
def hdX (x:List UInt8):Header:=Header.ofProof ⟨(List.replicate 8 0 ++ x).toArray⟩
def pubX (x:List UInt8):Pub:=pubOf (hdX x).vk (hdX x).stmt (sigOfX x)
structure BClaim where
  block:VPlacement
  weight:List E→E
  value:E
open LeanVM.Protocol.Verifier in
def BClaim.point (block:VPlacement) (z:List E) (v:E):BClaim:=⟨block,LeanVM.Protocol.Verifier.eqEval z,v⟩
open LeanVM.Protocol.Verifier in
def BClaim.onStack (c:BClaim):VStackClaim :=
  (fun x => c.block.eqAbove x * c.weight (x.take c.block.variableCount),c.value)
open LeanVM.Protocol.Verifier in
abbrev selE (s n:ℕ):List E:=LeanVM.Protocol.Verifier.selectorPoint s n
open LeanVM.Protocol.Verifier in
def sumClaimE (nu:ℕ) (parts:List (E × VPlacement × List E)) (value:E):BClaim :=
  ⟨⟨nu,0⟩,fun x => LeanVM.Protocol.Verifier.sumE (parts.map fun (c,blk,z) =>
    c * blk.eqAbove x * LeanVM.Protocol.Verifier.eqEval z (x.take blk.variableCount)),value⟩
def chBlk:VPlacement:=⟨20 + slotLog,0⟩
def dBlkE:VPlacement:=⟨20 + 2,CMain.dOff20⟩
def ksBlk:VPlacement:=⟨13 + slotLog,CMain.ksOff20⟩
def ksY2Off:ℕ:=CMain.ksY2Off20
def xOff:ℕ:=CMain.xOff20
def nuMainE:ℕ:=CMain.nu20
open LeanVM.Protocol.Verifier in
def tableClaimsE (T:List M3.Tab) (cl:List ColumnClaim):List (Com × BClaim) :=
  cl.filterMap fun c => (M3.colLoc T c.column).bind fun ji =>
    match T[ji.1]?.bind fun t => t.cols[ji.2]? with
    | some (.com rec off) => some (if rec then .crec else .main,
        BClaim.point ⟨(T[ji.1]?.map (·.τ)).getD 0,off⟩ c.point c.value)
    | _ => none
abbrev CallerOut:Type :=
  List E × List E × (List LeanVM.Protocol.Verifier.ColumnClaim × List E × List E) × (E × (List E→E))
def keccakClaimsE (blk:VPlacement) (co:CallerOut):List BClaim :=
  co.2.2.1.1.map (fun c => BClaim.point blk c.point c.value) ++ [⟨blk,co.2.2.2.2,co.2.2.2.1⟩]
def chFixedClaimsE (r v:List E) (pub:Pub):List BClaim :=
  ((List.range 4).map fun l => BClaim.point chBlk (r ++ selE (Lvm.chYSlotV1 + l) slotLog) (v.getD l 0)) ++
  ((pad43 pub.s).zipIdx.map fun (w,l) =>
    BClaim.point chBlk (selE 0 20 ++ selE l slotLog) (M3.kE w)) ++
  (pub.h.zipIdx.map fun (w,l) =>
    BClaim.point chBlk (selE (pub.n - 1) 20 ++ selE (Lvm.chYSlotV1 + l) slotLog) (M3.kE w))
def chLinkClaimsE (lo:ChLinkOut):List (Com × BClaim) :=
  let rho':=lo.shift.1
  let consts:=(List.range 17).map fun j =>
    BClaim.point chBlk (rho' ++ selE (8 + j) slotLog)
      (M3.kE (if 8 + j=16 then ⟨(0x80:UInt64) <<< 56⟩ else 0))
  ([(⟨chBlk,lo.ringIn.2,lo.ringIn.1⟩:BClaim),⟨chBlk,lo.ringY.2,lo.ringY.1⟩] ++ consts).map
    (.main,·)
def ksYPartE (l:ℕ) (pt:List E):VPlacement × List E :=
  if l < 14 then (ksBlk,pt ++ selE (50 + l) slotLog)
  else (⟨13,ksY2Off + (l - 14) * 2 ^ 13⟩,pt)
def ksOutputClaimsE (rk v:List E):List (Com × BClaim) :=
  (List.range 25).map fun l =>
    let bz:=ksYPartE l rk
    (.main,BClaim.point bz.1 bz.2 (v.getD l 0))
open LeanVM.Protocol.Verifier in
def ksLinkClaimsE (kchal:List E) (kshift:List E × E) (vals:List E):List (Com × BClaim) :=
  let om:=LeanVM.Protocol.Verifier.eqKernel (kchal.drop 13)
  let rho':=kshift.1
  let xlo:=rho'.take 9
  let sel:=Lvm.KG.selX 9 rho'
  let yC:=sumClaimE nuMainE ((List.range 25).map fun l =>
    let bz:=ksYPartE l rho'
    (om.getD l 0,bz.1,bz.2)) (vals.getD 0 0)
  let inC:=sumClaimE nuMainE ((List.range 25).map fun l =>
    (om.getD l 0,ksBlk,rho' ++ selE l slotLog)) (vals.getD 1 0)
  let mC:=sumClaimE 19 ((List.range 17).map (fun l =>
    (om.getD l 0,(⟨13,l * 2 ^ 14⟩:VPlacement),rho')) ++ (List.range 17).map fun l =>
    (om.getD l 0 * sel,(⟨9,l * 2 ^ 14 + ksSplit P20⟩:VPlacement),xlo)) (vals.getD 2 0)
  let xC:=sumClaimE nuMainE ((List.range 17).map fun l =>
    (om.getD l 0,(⟨9,xOff + l * 2 ^ 14⟩:VPlacement),xlo)) (vals.getD 3 0)
  [(.main,yC),(.main,inC),(.crec,mC),(.main,xC)]
def tapeClaimsE (tp:TapeOutE) (pub:Pub):List BClaim :=
  ((List.range 4).map fun l => BClaim.point dBlkE (tp.1 ++ selE l 2) (tp.2.1.getD l 0)) ++
  [⟨⟨nuMainE,0⟩,tp.2.2.2.d.ring.2,tp.2.2.2.d.ring.1⟩] ++
  (pub.h.zipIdx.map fun (w,l) =>
    BClaim.point dBlkE (selE (pub.n - 1) 20 ++ selE l 2) (M3.kE w))
def kgProgS (s:RecursionFast.Digest) (n:ℕ) :=
  tapeProg 20 1 0 s n >>= fun tp ↦
    (callerProg (9 + 4) >>= fun co ↦ ksLinkProg (9 + 4) 9 (contRows P20) >>= fun lo ↦
      VerifierProgram.ret (co,lo)) >>= fun kso ↦ VerifierProgram.ret (tp,kso)
abbrev KgOut:Type :=
  TapeOutE × (CallerOut × (List E × (List E × E) × List E))
def assembleS (T:List M3.Tab) (pub:Pub) (cl:List LeanVM.Protocol.Verifier.ColumnClaim)
    (kg:KgOut):List VStackClaim × List VStackClaim :=
  let ks:=kg.2.1
  let claims:List (Com × BClaim) :=
    tableClaimsE T cl ++
      (tapeClaimsE kg.1 pub ++ keccakClaimsE ksBlk ks).map (.main,·) ++
      ksOutputClaimsE ks.1 ks.2.1 ++
      ksLinkClaimsE kg.2.2.1 kg.2.2.2.1 kg.2.2.2.2
  let on (com:Com):=(claims.filter (·.1 == com)).map (·.2.onStack)
  (on .crec,on .main)
def busTabAccProg (tabs:Pub→List M3.Tab) (pub:Pub) :
    VerifierProgram (List LeanVM.Protocol.Verifier.ColumnClaim) :=
  Lvm.Acc.lbusTableAccProg P20 tabs pub P20.busDepth
def midS (tabs:Pub→List M3.Tab) (x:List UInt8) :
    VerifierProgram (List VStackClaim × List VStackClaim) :=
  let pub:=pubX x
  let T:=M3.sumcheckTabs (tabs pub)
  busTabAccProg tabs pub >>= fun cl ↦
    kgProgS (hdX x).s pub.n >>= fun kg ↦ VerifierProgram.ret (assembleS T pub cl kg)
end Lvm.VEq
end

-- LvmE2VSwitch.lean
section
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (errE eqAt)
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)
open Finset
open scoped ENNReal
def bitE2 (y:E2) (j:ℕ):Bool :=
  if j < 64 then y.re.toBitVec.getLsbD j else y.im.toBitVec.getLsbD (j - 64)
def basisE2 (j:ℕ):E2 :=
  if j < 64 then ⟨K.ofBits (2 ^ j),0⟩ else ⟨0,K.ofBits (2 ^ (j - 64))⟩
def bitE (b:Bool):E:=if b then 1 else 0
theorem eqAt_set_affine : ∀ (l:List E) (k m:ℕ),k < l.length → ∀ X:E,
    eqAt (l.set k X) m=(1 - X) * eqAt (l.set k 0) m + X * eqAt (l.set k 1) m
  | [],k,m,hk,X => absurd hk (by simp)
  | a :: l,0,m,_,X => by
    simp only [List.set_cons_zero,LeanVM.Protocol.KeccakGkr.eqAt_cons]
    split_ifs <;> ring
  | a :: l,k + 1,m,hk,X => by
    simp only [List.set_cons_succ,LeanVM.Protocol.KeccakGkr.eqAt_cons]
    rw [eqAt_set_affine l k (m / 2) (by simpa using hk) X]
    ring
theorem isMultiaffine_eqAt' (n m:ℕ):IsMultiaffine n fun X ↦ eqAt X m :=
  fun l hl k hk X ↦ eqAt_set_affine l k m (hl ▸ hk) X
private theorem isMultiaffine_congr {n:ℕ} {Φ Ψ:List E→E} (h:IsMultiaffine n Ψ)
    (he : ∀ l:List E,l.length=n→Φ l=Ψ l):IsMultiaffine n Φ:=by
  intro l hl k hk X
  rw [he _ (by rw [List.length_set,hl]),he _ (by rw [List.length_set,hl]),
    he _ (by rw [List.length_set,hl])]
  exact h l hl k hk X
theorem isMultiaffine_sum_eqAt (n N:ℕ) (c:ℕ→E) :
    IsMultiaffine n fun x ↦ ∑ i∈range N,eqAt x i * c i :=
  isMultiaffine_congr (Ψ:=fun x ↦ ∑ i∈range N,c i * eqAt x i)
    (IsMultiaffine.sum _ _ fun i _ ↦ (isMultiaffine_eqAt' n i).const_mul _)
    fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem toBitVec_zero_K:BF64.toBitVec (0:K)=0:=rfl
theorem bitE2_zero (j:ℕ):bitE2 0 j=false:=by
  unfold bitE2
  split_ifs <;> simp [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
theorem bitE2_add (a b:E2) (j:ℕ):bitE2 (a + b) j=(bitE2 a j ^^ bitE2 b j):=by
  unfold bitE2
  split_ifs <;>
    simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,BF64.add_def,BF64.toBitVec_ofBitVec,
      BitVec.getLsbD_xor]
private theorem bitE_xor (a b:Bool):bitE (a ^^ b)=bitE a + bitE b:=by
  cases a <;> cases b <;>
    simp [bitE,LeanVM.Protocol.Whir.Complete.one_add_one_E]
theorem bitE_injective:Function.Injective bitE:=by
  intro a b h
  cases a <;> cases b <;> simp_all [bitE]
def bitHom (j:ℕ):E2 →+ E where
  toFun x:=bitE (bitE2 x j)
  map_zero':=by rw [bitE2_zero]; rfl
  map_add' a b:=by rw [bitE2_add,bitE_xor]
theorem bitE_bitE2_add (a b:E2) (j:ℕ) :
    bitE (bitE2 (a + b) j)=bitE (bitE2 a j) + bitE (bitE2 b j) :=
  (bitHom j).map_add a b
theorem bitE_bitE2_sum (s:Finset ℕ) (f:ℕ→E2) (j:ℕ) :
    bitE (bitE2 (∑ k∈s,f k) j) = ∑ k∈s,bitE (bitE2 (f k) j) :=
  map_sum (bitHom j) f s
theorem getLsbD_ofBits_two_pow (k i:ℕ) (hi:i < 64) :
    (K.ofBits (2 ^ k)).toBitVec.getLsbD i=decide (k=i):=by
  show (BitVec.ofNat 64 (2 ^ k)).getLsbD i=_
  rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow,decide_eq_true hi,Bool.true_and]
theorem bitE2_basisE2 {k j:ℕ} (hk:k < 128) (hj:j < 128) :
    bitE2 (basisE2 k) j=decide (k=j):=by
  unfold bitE2 basisE2
  by_cases hk64:k < 64 <;> by_cases hj64:j < 64
  · simp only [hk64,hj64,ite_true]
    exact getLsbD_ofBits_two_pow k j hj64
  · simp only [hk64,hj64,ite_true,ite_false]
    rw [toBitVec_zero_K]
    exact (by simp:BitVec.getLsbD (0:BitVec 64) _=false).trans (decide_eq_false (by (clear * - k j hk hj hk64 hj64; omega))).symm
  · simp only [hk64,hj64,ite_true,ite_false]
    rw [toBitVec_zero_K]
    exact (by simp:BitVec.getLsbD (0:BitVec 64) _=false).trans (decide_eq_false (by (clear * - k j hk hj hk64 hj64; omega))).symm
  · simp only [hk64,hj64,ite_false]
    rw [getLsbD_ofBits_two_pow _ _ (by (clear * - j k hj hj64; omega))]
    simp only [decide_eq_decide]
    (clear * - k j hk hj hk64 hj64; omega)
theorem ext_bitE2 {x y:E2} (h : ∀ j < 128,bitE2 x j=bitE2 y j):x=y:=by
  refine QuadraticAlgebra.ext (BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_))
    (BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_))
  · have:=h i (by (clear * - i hi; omega))
    simpa [bitE2,hi] using this
  · have:=h (i + 64) (by (clear * - i hi; omega))
    simpa [bitE2] using this
theorem bitE_basisE2 {k j:ℕ} (hk:k < 128) (hj:j < 128) :
    bitE (bitE2 (basisE2 k) j)=if k=j then 1 else 0:=by
  rw [bitE2_basisE2 hk hj]
  by_cases h:k=j <;> simp [h,bitE]
theorem expand_E2 (x:E2):x = ∑ k∈range 128,if bitE2 x k then basisE2 k else 0:=by
  refine ext_bitE2 fun j hj ↦ bitE_injective ?_
  rw [bitE_bitE2_sum]
  have e : ∀ k∈range 128,bitE (bitE2 (if bitE2 x k then basisE2 k else 0) j) =
      if k=j then bitE (bitE2 x k) else 0:=by
    intro k hk
    have hk':=mem_range.1 hk
    by_cases hb:bitE2 x k
    · rw [ite_eq_left hb,bitE_basisE2 hk' hj,hb]
      rfl
    · rw [ite_eq_right hb,bitE2_zero]
      by_cases hkj:k=j
      · rw [ite_eq_left hkj,Bool.eq_false_iff.2 hb]
      · rw [ite_eq_right hkj]
        rfl
  rw [sum_congr rfl e,sum_ite_eq',ite_eq_left (mem_range.2 hj)]
theorem bitE_mul (x y:E2) (j:ℕ) :
    bitE (bitE2 (x * y) j) = ∑ k∈range 128,bitE (bitE2 x k) * bitE (bitE2 (basisE2 k * y) j):=by
  conv_lhs => rw [expand_E2 x]
  rw [sum_mul,bitE_bitE2_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  cases bitE2 x k
  · rw [ite_eq_right Bool.false_ne_true,zero_mul,bitE2_zero]
    simp [bitE]
  · rw [ite_eq_left rfl]
    simp [bitE]
private theorem foldl_mul_eq {R:Type*} [CommMonoid R] :
    ∀ (a:R) (l:List R),l.foldl (· * ·) a=a * l.foldl (· * ·) 1
  | a,[] => by simp
  | a,x :: l => by
    rw [List.foldl_cons,List.foldl_cons,foldl_mul_eq (a * x) l,foldl_mul_eq (1 * x) l,one_mul,
      mul_assoc]
private theorem sum_range_two_mul {M:Type*} [AddCommMonoid M] (f:ℕ→M) : ∀ N:ℕ,
    ∑ n∈range (2 * N),f n = ∑ k∈range N,(f (2 * k) + f (2 * k + 1))
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1)=2 * N + 1 + 1 by ring,sum_range_succ,sum_range_succ,sum_range_two_mul f N,
      sum_range_succ,add_assoc]
theorem sum_range_pow_succ {M:Type*} [AddCommMonoid M] (f:ℕ→M) (m:ℕ) :
    ∑ n∈range (2 ^ (m + 1)),f n = ∑ k∈range (2 ^ m),(f (2 * k) + f (2 * k + 1)):=by
  rw [pow_succ',sum_range_two_mul]
theorem eqAt_two_mul (a:E) (l:List E) (k:ℕ):eqAt (a :: l) (2 * k)=(1 + a) * eqAt l k:=by
  rw [LeanVM.Protocol.KeccakGkr.eqAt_cons,ite_eq_right (by (clear * - k; omega)),
    show 2 * k / 2=k by (clear * - k; omega)]
theorem eqAt_two_mul_add_one (a:E) (l:List E) (k:ℕ) :
    eqAt (a :: l) (2 * k + 1)=a * eqAt l k:=by
  rw [LeanVM.Protocol.KeccakGkr.eqAt_cons,ite_eq_left (by (clear * - k; omega)),
    show (2 * k + 1) / 2=k by (clear * - k; omega)]
theorem eqAtF_cons {F:Type} [Field F] (a:F) (l:List F) (n:ℕ) :
    eqAtF (a :: l) n=(if n % 2=1 then a else 1 + a) * eqAtF l (n / 2):=rfl
theorem eqAtF_two_mul {F:Type} [Field F] (a:F) (l:List F) (k:ℕ) :
    eqAtF (a :: l) (2 * k)=(1 + a) * eqAtF l k:=by
  rw [eqAtF_cons,ite_eq_right (by (clear * - k; omega)),show 2 * k / 2=k by (clear * - k; omega)]
theorem eqAtF_two_mul_add_one {F:Type} [Field F] (a:F) (l:List F) (k:ℕ) :
    eqAtF (a :: l) (2 * k + 1)=a * eqAtF l k:=by
  rw [eqAtF_cons,ite_eq_left (by (clear * - k; omega)),
    show (2 * k + 1) / 2=k by (clear * - k; omega)]
def rowWord (sv:List E2) (j:ℕ):K :=
  K.ofBits ((List.range 64).foldl (fun acc i ↦ if bitE2 (sv.getD i 0) j then acc + 2 ^ i else acc) 0)
def rowTarget (rr:List E) (sv:List E2):E :=
  ∑ j∈range 128,eqAt rr j * ofK (rowWord sv j)
def tensorStep (v:List E) (zr:E2 × E):List E :=
  (List.range 128).map fun j ↦
    (1 + zr.2) * v.getD j 0 +
      ∑ k∈range 128,if bitE2 (basisE2 k * zr.1) j then v.getD k 0 else 0
def tensorW (z:List E2) (r:List E):List E :=
  (List.zip z r).foldl tensorStep ((List.range 128).map fun j ↦ if j=0 then 1 else 0)
def rowWeight (z:List E2) (rr r:List E):E :=
  ∑ j∈range 128,eqAt rr j * (tensorW z r).getD j 0
def rowSwitch (z sv:List E2):VerifierProgram (E × (List E→E)) :=
  VerifierProgram.sampleChallenges 7 >>= fun rr ↦ pure (rowTarget rr sv,rowWeight z rr)
def SlicesTrueE2 (col:ℕ→K) (z sv:List E2):Prop :=
  sv.length=64 ∧ ∀ i < 64,
    sv.getD i 0 = ∑ n∈range (2 ^ z.length),
      if (col n).toBitVec.getLsbD i then eqAtF z n else 0
def RowColTrue (m:ℕ) (col:ℕ→K) (res:E × (List E→E)):Prop :=
  res.1 = ∑ n∈range (2 ^ m),res.2 (boolPoint m n) * ofK (col n)
private theorem getD_map_range (f:ℕ→E) {N k:ℕ} (hk:k < N) :
    ((List.range N).map f).getD k 0=f k:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hk]
theorem getD_tensorStep (v:List E) (zr:E2 × E) {k:ℕ} (hk:k < 128) :
    (tensorStep v zr).getD k 0=(1 + zr.2) * v.getD k 0 +
      ∑ k'∈range 128,if bitE2 (basisE2 k' * zr.1) k then v.getD k' 0 else 0 :=
  getD_map_range _ hk
theorem sum_Mz (v:List E) (zl y:E2) (j:ℕ) :
    ∑ k∈range 128,(∑ k'∈range 128,if bitE2 (basisE2 k' * zl) k then v.getD k' 0 else 0) *
        bitE (bitE2 (basisE2 k * y) j) =
      ∑ k'∈range 128,v.getD k' 0 * bitE (bitE2 (basisE2 k' * (zl * y)) j):=by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k' _ ↦ ?_
  rw [← mul_assoc,bitE_mul,mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hb:bitE2 (basisE2 k' * zl) k
  · rw [ite_eq_left hb,hb]
    simp [bitE]
  · rw [ite_eq_right hb,Bool.eq_false_iff.2 hb]
    simp [bitE]
theorem foldl_tensorStep : ∀ (z:List E2) (r:List E) (v:List E),r.length=z.length →
    ∀ j < 128,((List.zip z r).foldl tensorStep v).getD j 0 =
      ∑ n∈range (2 ^ z.length),eqAt r n *
        ∑ k∈range 128,v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j)
  | [],[],v,_,j,hj => by
    simp only [List.zip_nil_left,List.foldl_nil,List.length_nil,pow_zero,sum_range_one,
      LeanVM.Protocol.KeccakGkr.eqAt_nil,one_mul]
    have e : ∀ k∈range 128,v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF [] 0) j) =
        if k=j then v.getD k 0 else 0:=by
      intro k hk
      rw [show eqAtF ([]:List E2) 0=1 from rfl,mul_one,bitE_basisE2 (mem_range.1 hk) hj]
      split_ifs <;> simp
    rw [sum_congr rfl e,sum_ite_eq',ite_eq_left (mem_range.2 hj)]
  | zl :: z,rl :: r,v,h,j,hj => by
    rw [List.zip_cons_cons,List.foldl_cons,foldl_tensorStep z r _ (by simpa using h) j hj,
      List.length_cons,sum_range_pow_succ]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [eqAt_two_mul,eqAt_two_mul_add_one,eqAtF_two_mul,eqAtF_two_mul_add_one]
    have h1 : ∀ k,bitE (bitE2 (basisE2 k * ((1 + zl) * eqAtF z n)) j) =
        bitE (bitE2 (basisE2 k * eqAtF z n) j) + bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j):=by
      intro k
      rw [show basisE2 k * ((1 + zl) * eqAtF z n)=basisE2 k * eqAtF z n + basisE2 k * (zl * eqAtF z n)
        by ring,bitE_bitE2_add]
    have h2 : ∑ k∈range 128,(tensorStep v (zl,rl)).getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j) =
        (1 + rl) * ∑ k∈range 128,v.getD k 0 * bitE (bitE2 (basisE2 k * eqAtF z n) j) +
          ∑ k∈range 128,v.getD k 0 * bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j):=by
      rw [sum_congr rfl fun k hk ↦ by rw [getD_tensorStep v _ (mem_range.1 hk)],← sum_Mz]
      simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    simp only [h1,mul_add,sum_add_distrib]
    rw [h2]
    linear_combination (-eqAt r n * rl * ∑ k∈range 128,v.getD k 0 *
      bitE (bitE2 (basisE2 k * (zl * eqAtF z n)) j)) * LeanVM.Protocol.Whir.Complete.two_eq_zero_E
  | [],_ :: _,_,h,_,_ => absurd h (by simp)
  | _ :: _,[],_,h,_,_ => absurd h (by simp)
theorem basisE2_zero:basisE2 0=1:=by
  unfold basisE2
  rw [ite_eq_left (by norm_num)]
  rfl
theorem tensorW_eq (z:List E2) (r:List E) (hr:r.length=z.length) {j:ℕ} (hj:j < 128) :
    (tensorW z r).getD j 0 =
      ∑ n∈range (2 ^ z.length),eqAt r n * bitE (bitE2 (eqAtF z n) j):=by
  rw [tensorW,foldl_tensorStep z r _ hr j hj]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  have e : ∀ k∈range 128,((List.range 128).map fun j ↦ if j=0 then (1:E) else 0).getD k 0 *
      bitE (bitE2 (basisE2 k * eqAtF z n) j)=if k=0 then bitE (bitE2 (eqAtF z n) j) else 0:=by
    intro k hk
    rw [getD_map_range _ (mem_range.1 hk)]
    by_cases h0:k=0
    · rw [ite_eq_left h0,ite_eq_left h0,h0,basisE2_zero,one_mul,one_mul]
    · rw [ite_eq_right h0,ite_eq_right h0,zero_mul]
  rw [sum_congr rfl e,sum_ite_eq',ite_eq_left (mem_range.2 (by norm_num))]
theorem isMultiaffine_rowWeight (z:List E2) (rr:List E) :
    IsMultiaffine z.length (rowWeight z rr):=by
  refine isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length)
    fun n ↦ ∑ j∈range 128,eqAt rr j * bitE (bitE2 (eqAtF z n) j)) fun l hl ↦ ?_
  rw [rowWeight,sum_congr rfl fun j hj ↦ by rw [tensorW_eq z l hl (mem_range.1 hj)]]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ ↦ sum_congr rfl fun j _ ↦ by ring
theorem testBit_foldl_bits (b:ℕ→Bool) : ∀ N:ℕ,
    (List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0 < 2 ^ N ∧
      ∀ i,((List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0).testBit i =
        (decide (i < N) && b i)
  | 0 => ⟨by simp,fun i ↦ by simp⟩
  | N + 1 => by
    obtain ⟨hlt,hbit⟩:=testBit_foldl_bits b N
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    set f:=(List.range N).foldl (fun acc i ↦ if b i then acc + 2 ^ i else acc) 0
    by_cases hN:b N
    · rw [ite_eq_left hN]
      refine ⟨by rw [pow_succ]; (clear * - f N b hlt; omega),fun i ↦ ?_⟩
      rw [show f + 2 ^ N=2 ^ N * 1 + f by ring,Nat.testBit_two_pow_mul_add 1 hlt]
      by_cases hi:i < N
      · rw [ite_eq_left hi,hbit i]
        simp [hi,show i < N + 1 by (clear * - i N b hi; omega)]
      · rw [ite_eq_right hi]
        by_cases hiN:i=N
        · subst hiN
          simp [hN]
        · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by (clear * - i N b hi hiN; omega)))]
          simp only [show ¬ i < N + 1 by (clear * - i N b hi hiN; omega),decide_false,Bool.false_and]
    · rw [ite_eq_right hN]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by (clear * - N b; omega))),fun i ↦ ?_⟩
      rw [hbit i]
      by_cases hi:i < N
      · simp [hi,show i < N + 1 by (clear * - i N b hi; omega)]
      · by_cases hiN:i=N
        · subst hiN
          simp [hN]
        · simp only [show ¬ i < N by (clear * - hi; omega),show ¬ i < N + 1 by (clear * - i N b hi hiN; omega),decide_false,Bool.false_and]
theorem rowWord_bit (sv:List E2) {i:ℕ} (hi:i < 64) (j:ℕ) :
    (rowWord sv j).toBitVec.getLsbD i=bitE2 (sv.getD i 0) j:=by
  show (BitVec.ofNat 64 _).getLsbD i=_
  rw [BitVec.getLsbD_ofNat,(testBit_foldl_bits (fun i ↦ bitE2 (sv.getD i 0) j) 64).2 i]
  simp [hi]
def bitKHom (i:ℕ):K →+ E where
  toFun a:=bitE (a.toBitVec.getLsbD i)
  map_zero':=by
    rw [toBitVec_zero_K]
    simp [bitE]
  map_add' a b:=by
    simp only [BF64.add_def,BF64.toBitVec_ofBitVec,BitVec.getLsbD_xor,bitE_xor]
theorem bitE_getLsbD_sum (s:Finset ℕ) (f:ℕ→K) (i:ℕ) :
    bitE ((∑ n∈s,f n).toBitVec.getLsbD i) = ∑ n∈s,bitE ((f n).toBitVec.getLsbD i) :=
  map_sum (bitKHom i) f s
def trueRowE2 (col:ℕ→K) (z:List E2) (j:ℕ):K :=
  ∑ n∈range (2 ^ z.length),if bitE2 (eqAtF z n) j then col n else 0
def rowErr (col:ℕ→K) (z sv:List E2) (j:ℕ):E:=ofK (rowWord sv j - trueRowE2 col z j)
theorem slices_of_rows (col:ℕ→K) (z sv:List E2) (hsv:sv.length=64)
    (h : ∀ j < 128,rowWord sv j=trueRowE2 col z j):SlicesTrueE2 col z sv:=by
  refine ⟨hsv,fun i hi ↦ ext_bitE2 fun j hj ↦ bitE_injective ?_⟩
  rw [← rowWord_bit sv hi j,h j hj,trueRowE2,bitE_getLsbD_sum,bitE_bitE2_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  cases hb:bitE2 (eqAtF z n) j <;> cases hc:(col n).toBitVec.getLsbD i <;>
    simp [hb,hc,bitE2_zero]
theorem slices_of_zeroOn (col:ℕ→K) (z sv:List E2) (hsv:sv.length=64)
    (h:LeanVM.Protocol.KeccakGkr.ZeroOn (rowErr col z sv) [] 7):SlicesTrueE2 col z sv:=by
  rw [LeanVM.Protocol.KeccakGkr.zeroOn_nil] at h
  refine slices_of_rows col z sv hsv fun j hj ↦ ?_
  have h0:=h j (by norm_num; exact hj)
  rw [rowErr,show ofK (rowWord sv j - trueRowE2 col z j) =
    algebraMap K E (rowWord sv j - trueRowE2 col z j) from rfl,map_sub,sub_eq_zero] at h0
  exact (algebraMap K E).injective h0
theorem eqAt_boolPoint : ∀ (m n n':ℕ),n < 2 ^ m→n' < 2 ^ m →
    eqAt (boolPoint m n) n'=if n'=n then 1 else 0
  | 0,n,n',hn,hn' => by
    rw [show n=0 by simpa using hn,show n'=0 by simpa using hn']
    simp
  | m + 1,n,n',hn,hn' => by
    rw [pow_succ] at hn hn'
    rw [LeanVM.Protocol.Whir.Complete.boolPoint_succ,LeanVM.Protocol.KeccakGkr.eqAt_cons,
      eqAt_boolPoint m (n / 2) (n' / 2) (by (clear * - n m n' hn; omega)) (by (clear * - n' m n hn'; omega)),Nat.testBit_zero]
    have e:(n'=n)↔(n' / 2=n / 2∧(n' % 2=1↔n % 2=1)):=by (clear * - n' n m; omega)
    by_cases hq:n' / 2=n / 2 <;> by_cases ha:n % 2=1 <;> by_cases hb:n' % 2=1 <;>
      simp [e,ha,hb,hq,LeanVM.Protocol.Whir.Complete.one_add_one_E]
theorem rowWeight_boolPoint (z:List E2) (rr:List E) {n:ℕ} (hn:n < 2 ^ z.length) :
    rowWeight z rr (boolPoint z.length n) =
      ∑ j∈range 128,eqAt rr j * bitE (bitE2 (eqAtF z n) j):=by
  unfold rowWeight
  refine sum_congr rfl fun j hj ↦ ?_
  rw [tensorW_eq z _ (LeanVM.Protocol.Whir.Complete.length_boolPoint _ _) (mem_range.1 hj)]
  congr 1
  rw [sum_congr rfl fun n' hn' ↦ by rw [eqAt_boolPoint _ _ _ hn (mem_range.1 hn')]]
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq',ite_eq_left (mem_range.2 hn)]
theorem ofK_trueRowE2 (col:ℕ→K) (z:List E2) (j:ℕ) :
    ofK (trueRowE2 col z j) = ∑ n∈range (2 ^ z.length),bitE (bitE2 (eqAtF z n) j) * ofK (col n):=by
  rw [trueRowE2,show ofK (∑ n∈range (2 ^ z.length),if bitE2 (eqAtF z n) j then col n else 0) =
    algebraMap K E (∑ n∈range (2 ^ z.length),if bitE2 (eqAtF z n) j then col n else 0) from rfl,
    map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  by_cases hb:bitE2 (eqAtF z n) j
  · rw [ite_eq_left hb,hb,show bitE true=1 from rfl,one_mul]
    rfl
  · rw [ite_eq_right hb,Bool.eq_false_iff.2 hb,show bitE false=0 from rfl,zero_mul,map_zero]
theorem zeroOn_of_rowCol (col:ℕ→K) (z sv:List E2) (rr:List E) (hrr:rr.length=7)
    (h:RowColTrue z.length col (rowTarget rr sv,rowWeight z rr)) :
    LeanVM.Protocol.KeccakGkr.ZeroOn (rowErr col z sv) rr 7:=by
  rw [LeanVM.Protocol.KeccakGkr.zeroOn_full _ hrr]
  unfold RowColTrue at h
  dsimp only at h
  rw [sum_congr rfl fun n hn ↦ by rw [rowWeight_boolPoint z rr (mem_range.1 hn)]] at h
  have h2 : ∑ n∈range (2 ^ z.length),
      (∑ j∈range 128,eqAt rr j * bitE (bitE2 (eqAtF z n) j)) * ofK (col n) =
        ∑ j∈range 128,eqAt rr j * ofK (trueRowE2 col z j):=by
    simp only [ofK_trueRowE2,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun n _ ↦ by ring
  rw [h2,rowTarget] at h
  rw [show (2:ℕ) ^ 7=128 from rfl]
  have e : ∀ j,rowErr col z sv j=ofK (rowWord sv j) - ofK (trueRowE2 col z j):=fun j ↦
    map_sub (algebraMap K E) _ _
  simp only [e,mul_sub,sum_sub_distrib]
  rw [h,sub_self]
section Doom
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ} {εmax T:ℝ≥0∞}
theorem rowSwitchSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (col:β→ℕ→K)
    (R:β→Prop) (z sv:List E2) (hsv:sv.length=64) :
    Nonempty (Spec (rowSwitch z sv) (Doomed C (fun q ↦ SlicesTrueE2 (col q) z sv∧R q))
      (fun res h ↦ Doomed C (fun q ↦ RowColTrue z.length (col q) res∧R q) h) εmax
      ((∑ _i∈range 7,(L₀:ℝ≥0∞) * errE 1) + T) T):=by
  refine ⟨Spec.congr (p:=VerifierProgram.sampleChallenges 7 >>= fun rr ↦
      VerifierProgram.ret (rowTarget rr sv,rowWeight z rr)) rfl ?_⟩
  refine ((Lvm.KG.zeroSpec (n:=7) (m:=7) (εmax:=εmax) (T:=T) hst hcard
      (fun q ↦ rowErr (col q) z sv) R le_rfl).mono
      (fun _ hd q hq ⟨hz,hR⟩ ↦ hd q hq ⟨slices_of_zeroOn (col q) z sv hsv hz,hR⟩)
      (fun _ _ h ↦ h) le_rfl (by rw [sum_const,card_range,nsmul_eq_mul]) le_rfl).bind'
    fun rr ↦ (Spec.ret _).mono (fun _ hd q hq ⟨hc,hR⟩ ↦ hd.2 q hq ⟨zeroOn_of_rowCol (col q) z sv rr hd.1 hc,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Doom
def wordW (z:List E2) (r:List E):E6 :=
  (List.zipWith (fun zl rl ↦ e2ToE6 zl * Quad.C rl + (1 + e2ToE6 zl) * (1 + Quad.C rl)) z r).foldl
    (· * ·) 1
def wordClaimsE2 (blk:Lvm.VEq.VPlacement) (z:List E2) (v:E2) :
    Lvm.VEq.BClaim × Lvm.VEq.BClaim :=
  (⟨blk,fun x ↦ (wordW z x).re,ofK v.re⟩,⟨blk,fun x ↦ (wordW z x).im,ofK v.im⟩)
def BHolds (c:Lvm.VEq.BClaim) (col:ℕ→K):Prop :=
  ∑ n∈range (2 ^ c.block.variableCount),c.weight (boolPoint c.block.variableCount n) *
    ofK (col (c.block.index + n))=c.value
theorem wordW_cons (zl:E2) (z:List E2) (rl:E) (r:List E) :
    wordW (zl :: z) (rl :: r) =
      (e2ToE6 zl * algebraMap E E6 rl + (1 + e2ToE6 zl) * (1 + algebraMap E E6 rl)) * wordW z r:=by
  unfold wordW
  rw [List.zipWith_cons_cons,List.foldl_cons,foldl_mul_eq,one_mul]
  rfl
theorem wordW_nil (r:List E):wordW [] r=1:=by
  unfold wordW
  rw [List.zipWith_nil_left,List.foldl_nil]
theorem e2ToE6_re (y:E2):(e2ToE6 y).re=ofK y.re:=rfl
theorem e2ToE6_im (y:E2):(e2ToE6 y).im=ofK y.im:=rfl
theorem e6_sum_eq (a:ℕ→E) (y:ℕ→E2) (N:ℕ) :
    (∑ n∈range N,algebraMap E E6 (a n) * e2ToE6 (y n):E6) =
      ⟨∑ n∈range N,a n * ofK (y n).re,∑ n∈range N,a n * ofK (y n).im⟩:=by
  induction N with
  | zero => simp only [sum_range_zero]; rfl
  | succ N ih =>
    rw [sum_range_succ,ih]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [sum_range_succ,QuadraticAlgebra.re_add]
      rw [mul_comm (algebraMap E E6 (a N)),← Quad.C_eq_algebraMap,Quad.re_mul_C,mul_comm,
        e2ToE6_re]
    · simp only [sum_range_succ,QuadraticAlgebra.im_add]
      rw [mul_comm (algebraMap E E6 (a N)),← Quad.C_eq_algebraMap,Quad.im_mul_C,mul_comm,
        e2ToE6_im]
theorem wordW_eq_sum : ∀ (z:List E2) (r:List E),r.length=z.length →
    wordW z r = ∑ n∈range (2 ^ z.length),algebraMap E E6 (eqAt r n) * e2ToE6 (eqAtF z n)
  | [],[],_ => by simp [wordW_nil,eqAtF]
  | zl :: z,rl :: r,h => by
    rw [wordW_cons,wordW_eq_sum z r (by simpa using h),List.length_cons,sum_range_pow_succ,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eqAt_two_mul,eqAt_two_mul_add_one,eqAtF_two_mul,eqAtF_two_mul_add_one]
    simp only [map_mul,map_add,map_one]
    ring
  | [],_ :: _,h => absurd h (by simp)
  | _ :: _,[],h => absurd h (by simp)
theorem one_add_one_E6:(1:E6) + 1=0:=by
  rw [← map_one (algebraMap E E6),← map_add,LeanVM.Protocol.Whir.Complete.one_add_one_E,map_zero]
theorem wordW_boolPoint : ∀ (z:List E2) (n:ℕ),
    wordW z (boolPoint z.length n)=e2ToE6 (eqAtF z n)
  | [],n => by simp [wordW_nil,eqAtF]
  | zl :: z,n => by
    rw [List.length_cons,LeanVM.Protocol.Whir.Complete.boolPoint_succ,wordW_cons,wordW_boolPoint z,
      eqAtF_cons,map_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [ite_eq_right (by simp [Nat.testBit_zero,h]),
        ite_eq_right (by (clear * - n h; omega))]
      simp
    · rw [ite_eq_left (by simp [Nat.testBit_zero,h]),ite_eq_left h,
        map_one,one_add_one_E6]
      simp
theorem wordClaimE2 (blk:Lvm.VEq.VPlacement) (z:List E2) (hz:z.length=blk.variableCount)
    (v:E2) (col:ℕ→K) :
    (∑ n∈range (2 ^ z.length),eqAtF z n * Quad.C (col (blk.index + n))=v) ↔
      (BHolds (wordClaimsE2 blk z v).1 col∧BHolds (wordClaimsE2 blk z v).2 col):=by
  simp only [BHolds,wordClaimsE2]
  rw [← hz]
  simp only [wordW_boolPoint,e2ToE6_re,e2ToE6_im]
  have hre:(∑ n∈range (2 ^ z.length),eqAtF z n * Quad.C (col (blk.index + n))).re =
      ∑ n∈range (2 ^ z.length),(eqAtF z n).re * col (blk.index + n):=by
    rw [← QuadraticAlgebra.reₗ_apply (R:=K),map_sum]
    exact sum_congr rfl fun n _ ↦ Quad.re_mul_C _ _
  have him:(∑ n∈range (2 ^ z.length),eqAtF z n * Quad.C (col (blk.index + n))).im =
      ∑ n∈range (2 ^ z.length),(eqAtF z n).im * col (blk.index + n):=by
    rw [← QuadraticAlgebra.imₗ_apply (R:=K),map_sum]
    exact sum_congr rfl fun n _ ↦ Quad.im_mul_C _ _
  have hE : ∀ (f:ℕ→K) (w:K),
      (∑ n∈range (2 ^ z.length),ofK (f n) * ofK (col (blk.index + n))=ofK w) ↔
        ∑ n∈range (2 ^ z.length),f n * col (blk.index + n)=w:=by
    intro f w
    have e : ∑ n∈range (2 ^ z.length),ofK (f n) * ofK (col (blk.index + n)) =
        algebraMap K E (∑ n∈range (2 ^ z.length),f n * col (blk.index + n)):=by
      rw [map_sum]
      exact sum_congr rfl fun n _ ↦ (map_mul (algebraMap K E) _ _).symm
    rw [e]
    exact (algebraMap K E).injective.eq_iff
  rw [QuadraticAlgebra.ext_iff,hre,him,hE,hE]
theorem wordW_eq (z:List E2) (r:List E) (hr:r.length=z.length) :
    wordW z r=⟨∑ n∈range (2 ^ z.length),eqAt r n * ofK (eqAtF z n).re,
      ∑ n∈range (2 ^ z.length),eqAt r n * ofK (eqAtF z n).im⟩:=by
  rw [wordW_eq_sum z r hr,e6_sum_eq]
theorem isMultiaffine_wordW (z:List E2) :
    IsMultiaffine z.length (fun x ↦ (wordW z x).re)∧IsMultiaffine z.length (fun x ↦ (wordW z x).im):=by
  refine ⟨isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length) fun n ↦ ofK (eqAtF z n).re) fun l hl ↦ ?_,
    isMultiaffine_congr (isMultiaffine_sum_eqAt _ (2 ^ z.length) fun n ↦ ofK (eqAtF z n).im) fun l hl ↦ ?_⟩
  · rw [wordW_eq z l hl]
  · rw [wordW_eq z l hl]
end Lvm.E2V
end

-- LvmE2VProg.lean
section
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
abbrev gC1:ℕ:=1
abbrev gC2:ℕ:=2
abbrev gC3:ℕ:=2
abbrev gC46:ℕ:=6
section Alg
variable {F:Type} [Field F] [Algebra K F]
abbrev kF (a:K):F:=algebraMap K F a
abbrev nF (n:ℕ):F:=kF (K.ofBits n)
def bitF (b:Bool):F:=if b then 1 else 0
structure KClaim (F:Type) where
  value:F
  mu:List F
  point:List F
  weights:List F
def instWeightsF (s:F):List F :=
  let sPowers:=powersF s embedBits
  rmfeEmbed.map fun e ↦
    sumF ((List.range embedBits).filterMap fun b ↦ if e.testBit b then some (sPowers.getD b 0) else none)
def linearTransposeF (w:List F):List F :=
  let w:=w.toArray
  let g:Array F:=(List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns:Array F:=((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumF ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0
def firstWeightsF (lanesPt:List F):List F :=
  (List.range keccakBits).map fun j ↦ (eqKernelF lanesPt).getD (j / 64) 0 * nF (2 ^ (j % 64))
def projectedF (claim:KClaim F) (product:List F):F :=
  sumF ((List.range productBits).map fun c ↦
    sumF ((List.zip claim.mu rmfeProject).filterMap fun (m,mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
def iotaSF (sh:LeanVM.Protocol.KeccakGkr.Shape) (logSteps step:ℕ) (claim:KClaim F):F :=
  let segments:=eqKernelF (claim.point.drop (logSteps - 4))
  sumF ((List.range sh.segments).map fun segment ↦
    let constant:=keccakRC.getD (sh.depth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumF ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
def firstClaimSF (sh:LeanVM.Protocol.KeccakGkr.Shape) (inst segment lanesPt output:List F)
    (committed:F):KClaim F :=
  ⟨committed + (eqKernelF segment).getD (sh.segments - 1) 0 * dotF ((eqKernelF lanesPt).take 25) output,
    eqKernelF (inst.take 4),inst.drop 4 ++ segment,firstWeightsF lanesPt⟩
def slotWeightsF (logSteps:ℕ) (claim:KClaim F) (first count:ℕ):List (List F) :=
  let segments:=eqKernelF (claim.point.drop (logSteps - 4))
  let weights:=claim.weights.toArray
  let rows:Array (Array F):=(List.range count).foldl (fun rows segment ↦
    (List.range keccakBits).foldl (fun rows j ↦
      rows.modify (25 * (first + segment) + j / 64) fun row ↦
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ qkeccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList
def foldRowsF (slot:List F) (rows:List (List F)):List F :=
  (slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) rows).headD []
def iotaF (ρ μ:List F) (i:ℕ):F:=eqAtF ρ (i / 16) * μ.getD (i % 16) 0
def eqBitF (a:F) (b:Bool):F:=if b then a else 1 + a
structure MS4F (F:Type) where
  v00:F
  v01:F
  v10:F
  v11:F
def MS4F.get (q:MS4F F):Bool→Bool→F
  | false,false => q.v00
  | false,true => q.v01
  | true,false => q.v10
  | true,true => q.v11
def msStepF (a r:F) (tb:Bool) (q:MS4F F):MS4F F :=
  let f:Bool→Bool→F:=fun c s =>
    (1 + a) * eqBitF r c * q.get false (Lvm.WK.nextS c s tb) +
      a * eqBitF r (!c) * q.get c (Lvm.WK.nextS (!c) s tb)
  ⟨f false false,f false true,f true false,f true true⟩
def msTailF:List F→List F→ℕ→MS4F F
  | a :: σ,r :: ρ,t => msStepF a r (t % 2 == 1) (msTailF σ ρ (t / 2))
  | _,_,t => ⟨1,if 1≤t then 1 else 0,0,0⟩
def msEvalF (ρ μ σ:List F) (base t:ℕ):F :=
  let q:=msTailF (σ.drop 4) (ρ.take (σ.length - 4)) (t / 16)
  eqAtF (ρ.drop (σ.length - 4)) (base / 2 ^ σ.length) *
    sumF ((List.range 16).map fun d =>
      eqAtF (σ.take 4) d * μ.getD ((d + 1) % 16) 0 * q.get (d == 15) (decide (t % 16 < (d + 1) % 16)))
def thrTailF:List F→ℕ→F × F
  | r :: ρ,t =>
    let q:=thrTailF ρ (t / 2)
    let tb:=t % 2 == 1
    let g:Bool→F:=fun s =>
      (1 + r) * (if Lvm.WK.nextS false s tb then q.2 else q.1) +
        r * (if Lvm.WK.nextS true s tb then q.2 else q.1)
    (g false,g true)
  | [],t => (1,if 1≤t then 1 else 0)
def thrEvalF (ρ μ:List F) (t:ℕ):F :=
  let q:=thrTailF ρ (t / 16)
  sumF ((List.range 16).map fun d => μ.getD d 0 * (if t % 16 < d then q.2 else q.1))
def padDotF (ω:List F) (y:ℕ→Bool):F :=
  sumF ((List.range 1600).map fun j ↦ ω.getD j 0 * bitF (Lvm.KG.pad43Bit y j))
def wireTargetF (s:RecursionFast.Digest) (n:ℕ) (claim:KClaim F):F :=
  claim.value + iotaF claim.point claim.mu 0 * padDotF claim.weights (Lvm.KG.digestBits s) +
    padDotF claim.weights (fun _ ↦ false) *
      (thrEvalF claim.point claim.mu (n - 1) + iotaF claim.point claim.mu 0)
def slotWF (b:ℕ) (W:ℕ→ℕ→F) (τ:List F) (z:ℕ):F :=
  sumF ((List.range (2 ^ b)).map fun o ↦ eqAtF τ o * W o z)
def dWF (ω:List F) (l z:ℕ):F:=ω.getD (8 + 64 * l + z) 0
end Alg
def verifyKeccakLayerE2 (sh:LeanVM.Protocol.KeccakGkr.Shape) (logSteps step:ℕ) (claim:KClaim E2) :
    VerifierProgram (KClaim E2) :=
  e2Reads productBits >>= fun product ↦
  VerifierProgram.require (projectedF claim product + iotaSF sh logSteps step claim * sumF claim.mu =
    claim.value) >>= fun _ ↦
  e2Sep >>= fun _ ↦
  e2Sample gC46 >>= fun s ↦
  let mu:=instWeightsF s
  let kappa:=sumF mu
  packRoundsE2 gC3 claim.point (polyEvalF product s) 1 >>= fun vsp ↦
  sumcheckE2 gC3 vsp.1 4 (List.replicate keccakLocalBits none) >>= fun lv ↦
  e2Reads 3 >>= fun t ↦
  let eq:=eqKernelF lv.1
  let t0:=t.getD 0 0
  let t1:=t.getD 1 0
  let t2:=t.getD 2 0
  VerifierProgram.require
    (vsp.2.1 * dotF (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2)=lv.2) >>=
    fun _ ↦
  e2Sample gC2 >>= fun beta ↦
  let weights:=(List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  pure ⟨t0 + beta * (t1 + beta * t2),mu,vsp.2.2,linearTransposeF weights⟩
def keccakLayersE2 (sh:LeanVM.Protocol.KeccakGkr.Shape) (logSteps:ℕ) :
    List ℕ→KClaim E2→VerifierProgram (KClaim E2)
  | [],claim => pure claim
  | step :: steps,claim =>
    verifyKeccakLayerE2 sh logSteps step claim >>= fun claim ↦ keccakLayersE2 sh logSteps steps claim
def tapeGkrE2 (h:ℕ) (inst output:List E2):VerifierProgram (KClaim E2) :=
  e2Samples gC1 keccakLaneBits >>= fun lanesPt ↦
  keccakLayersE2 LeanVM.Protocol.KeccakGkr.Shape.tape h (List.range 24)
    (firstClaimSF LeanVM.Protocol.KeccakGkr.Shape.tape inst [] lanesPt output 0)
structure SlotOutE2 where
  sl:List E2 × E2
  sv:List E2
  row:E × (List E→E)
def slotProgE2 (b sb blk:ℕ) (W:ℕ→ℕ→E2) (pt:List E2) (v:E2):VerifierProgram SlotOutE2 :=
  sumcheckE2 gC2 v 3 (List.replicate b none) >>= fun sl ↦
  e2Reads 64 >>= fun sv ↦
  VerifierProgram.require (sl.2=sumF ((List.range 64).map fun z ↦ slotWF b W sl.1 z * sv.getD z 0)) >>=
    fun _ ↦
  rowSwitch (pt ++ sl.1 ++ selPtF blk sb) sv >>= fun row ↦
  pure ⟨sl,sv,row⟩
structure WireChOutE2 where
  sc:List E2 × E2
  g:List E2
  d:SlotOutE2
def wireChProgE2 (w sb dsel:ℕ) (s:RecursionFast.Digest) (n:ℕ) (claim:KClaim E2) :
    VerifierProgram WireChOutE2 :=
  sumcheckE2 gC2 (wireTargetF s n claim) 3 (List.replicate w none) >>= fun sc ↦
  e2Reads 1 >>= fun g ↦
  VerifierProgram.require (sc.2=msEvalF claim.point claim.mu sc.1 0 (n - 1) * g.getD 0 0) >>= fun _ ↦
  slotProgE2 2 sb dsel (dWF claim.weights) sc.1 (g.getD 0 0) >>= fun d ↦
  pure ⟨sc,g,d⟩
abbrev TapeOutE2:Type:=List E2 × List E2 × KClaim E2 × WireChOutE2
def tapeProgE2 (w sb dsel:ℕ) (s:RecursionFast.Digest) (n:ℕ):VerifierProgram TapeOutE2 :=
  e2Sep >>= fun _ ↦
  e2Samples gC1 w >>= fun r ↦
  e2Reads 25 >>= fun v ↦
  tapeGkrE2 w r v >>= fun claim ↦
  VerifierProgram.require (1≤n∧n≤2 ^ w) >>= fun _ ↦
  wireChProgE2 w sb dsel s n claim >>= fun wo ↦
  pure (r,v,claim,wo)
end Lvm.E2V
end
