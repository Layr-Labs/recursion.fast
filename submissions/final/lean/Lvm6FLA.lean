import LvmWiringXF
import LvmQTypedSWire

-- Lvm6FLB.lean
section
set_option autoImplicit false
namespace Lvm.Typed.K
open Lvm.Loop
def trs {α:Type} (lo len:α→ℕ):List α→ℕ→List (ℕ × ℕ × ℕ)
  | [],_ => []
  | c :: L,k => (lo c,lo c + len c,k) :: trs lo len L (k + 1)
theorem trs_ge {α:Type} (lo len:α→ℕ) : ∀ (L:List α) (k:ℕ),∀ x∈trs lo len L k,k≤x.2.2
  | [],_,x,hx => by simp [trs] at hx
  | c :: L,k,x,hx => by
    simp only [trs,List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]
    · have:=trs_ge lo len L (k + 1) x hx
      omega
theorem trs_wf {α:Type} (lo len:α→ℕ) : ∀ (L:List α) (k:ℕ),∀ x∈trs lo len L k,x.1≤x.2.1
  | [],_,x,hx => by simp [trs] at hx
  | c :: L,k,x,hx => by
    simp only [trs,List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact Nat.le_add_right _ _
    · exact trs_wf lo len L (k + 1) x hx
theorem trs_find {α:Type} [Inhabited α] (lo len:α→ℕ) (r:ℕ) : ∀ (L:List α) (k:ℕ),
    ((trs lo len L k).find? fun x ↦ decide (x.1≤r∧r < x.2.1)).map (fun x ↦ L.getD (x.2.2 - k) default) =
      L.find? fun c ↦ decide (lo c≤r∧r < lo c + len c)
  | [],_ => rfl
  | c :: L,k => by
    by_cases h:lo c≤r∧r < lo c + len c
    · rw [trs,List.find?_cons_of_pos (by simpa using h),List.find?_cons_of_pos (by simpa using h)]
      simp
    · rw [trs,List.find?_cons_of_neg (by simpa using h),List.find?_cons_of_neg (by simpa using h),
        ← trs_find lo len r L (k + 1)]
      cases hf:(trs lo len L (k + 1)).find? (fun x ↦ decide (x.1≤r∧r < x.2.1)) with
      | none => rfl
      | some x =>
        have hx:=trs_ge lo len L (k + 1) x (List.mem_of_find?_eq_some hf)
        obtain ⟨d,hd⟩ : ∃ d,x.2.2=k + 1 + d:=⟨x.2.2 - (k + 1),by omega⟩
        simp only [Option.map_some,hd,show k + 1 + d - k=d + 1 by omega,
          show k + 1 + d - (k + 1)=d by omega,List.getD_cons_succ]
def tblX (a:Array XChunk):Array (ℕ × ℕ × ℕ):=(trs XChunk.r0 XChunk.n a.toList 0).toArray
def tblR (l:List RChunk):Array (ℕ × ℕ × ℕ):=(trs RChunk.s0 RChunk.n l 0).toArray
structure SC where
  xt:Array (Array (ℕ × ℕ × ℕ))
  kt:Array (Array (ℕ × ℕ × ℕ))
  et:Array (Array (ℕ × ℕ × ℕ))
def SC.of (F:FL):SC :=
  ⟨F.xch.map tblX,F.bl.map fun B ↦ tblR B.chK,F.bl.map fun B ↦ tblR B.chE⟩
def sortedB (a:Array (ℕ × ℕ × ℕ)):Bool:=decide (a.toList.Pairwise fun x y ↦ x.2.1≤y.1)
def SC.okB (C:SC):Bool:=C.xt.all sortedB && C.kt.all sortedB && C.et.all sortedB
theorem sortedB_getD (A:Array (Array (ℕ × ℕ × ℕ))) (h:A.all sortedB=true) (b:ℕ) :
    sortedB (A.getD b #[])=true:=by
  by_cases hb:b < A.size
  · rw [Array.all_eq_true] at h
    simpa [Array.getD,hb] using h b hb
  · simp [Array.getD,hb,sortedB]
theorem getD_map_tbl {β:Type} [Inhabited β] (A:Array β) (g:β→Array (ℕ × ℕ × ℕ)) (hg:g default = #[])
    (b:ℕ):(A.map g).getD b #[]=g (A.getD b default):=by
  by_cases hb:b < A.size
  · simp [Array.getD,hb]
  · simp [Array.getD,hb,hg]
def bsI (a:Array (ℕ × ℕ × ℕ)) (n:ℕ):Option ℕ:=FL.bsRec a n 0 a.size (a.size + 1)
theorem bsI_trs {α:Type} [Inhabited α] (lo len:α→ℕ) (L:List α) (r:ℕ)
    (hs:sortedB (trs lo len L 0).toArray=true) :
    (bsI (trs lo len L 0).toArray r).map (fun i ↦ L.getD i default) =
      L.find? fun c ↦ decide (lo c≤r∧r < lo c + len c):=by
  unfold bsI
  rw [bsRec_eq,fl_bsLoop_spec _ _ (by simpa [sortedB] using hs)
    (by simpa using trs_wf lo len L 0),← trs_find lo len r L 0]
  simp only [Option.map_map]
  rfl
def slotRB (C:SC) (F:FL) (b r jf:ℕ):ℕ :=
  match bsI (C.xt.getD b #[]) r with
  | some i =>
    let c:=(F.xch.getD b #[]).toList.getD i default
    c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0
theorem slotRB_eq (F:FL) (h:(SC.of F).okB=true) (b r jf:ℕ) :
    slotRB (SC.of F) F b r jf=F.slotR b r jf:=by
  simp only [SC.okB,Bool.and_eq_true] at h
  have hs:=sortedB_getD _ h.1.1 b
  have hx:(SC.of F).xt.getD b #[]=tblX (F.xch.getD b #[]):=getD_map_tbl _ _ rfl b
  rw [hx] at hs
  have key:=bsI_trs XChunk.r0 XChunk.n (F.xch.getD b #[]).toList r hs
  unfold slotRB FL.slotR
  rw [hx,← Array.find?_toList,← key]
  unfold tblX
  cases bsI (trs XChunk.r0 XChunk.n (F.xch.getD b #[]).toList 0).toArray r <;> rfl
def slotWordB (C:SC) (F:FL) (b:ℕ) (τ:Ty) (s jf m:ℕ):ℕ :=
  let B:=F.bl.getD b default
  match bsI ((match τ with | .K => C.kt | .E => C.et).getD b #[]) s with
  | some i =>
    let c:=(B.ch τ).getD i default
    c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0
theorem slotWordB_eq (F:FL) (h:(SC.of F).okB=true) (b:ℕ) (τ:Ty) (s jf m:ℕ) :
    slotWordB (SC.of F) F b τ s jf m=(F.bl.getD b default).slotWord τ s jf m:=by
  simp only [SC.okB,Bool.and_eq_true] at h
  have hT:((match τ with | .K => (SC.of F).kt | .E => (SC.of F).et).getD b #[]) =
      tblR ((F.bl.getD b default).ch τ):=by
    cases τ
    · exact getD_map_tbl _ (fun B:BLay ↦ tblR B.chK) rfl b
    · exact getD_map_tbl _ (fun B:BLay ↦ tblR B.chE) rfl b
  have hs:sortedB (tblR ((F.bl.getD b default).ch τ))=true:=by
    rw [← hT]
    cases τ
    · exact sortedB_getD _ h.1.2 b
    · exact sortedB_getD _ h.2 b
  have key:=bsI_trs RChunk.s0 RChunk.n ((F.bl.getD b default).ch τ) s hs
  unfold slotWordB BLay.slotWord
  rw [hT,← key]
  unfold tblR
  cases bsI (trs RChunk.s0 RChunk.n ((F.bl.getD b default).ch τ) 0).toArray s <;> rfl
def wordCB (C:SC) (F:FL) (b:ℕ) (τ:Ty) (n s jf m:ℕ):ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => slotWordB C F b τ s jf m
theorem wordCB_eq (F:FL) (h:(SC.of F).okB=true) (b:ℕ) (τ:Ty) (n s jf m:ℕ) :
    wordCB (SC.of F) F b τ n s jf m=F.wordC (F.bl.getD b default) τ n s jf m:=by
  unfold wordCB FL.wordC
  simp only [slotWordB_eq F h]
  rfl
def wordKFB (C:SC) (F:FL) (n:ℕ):ℕ :=
  match F.ownerF .K n with
  | some b =>
    let B:=F.bl.getD b default
    let off:=n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => wordCB C F b .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0
theorem wordKFB_eq (F:FL) (h:(SC.of F).okB=true) (n:ℕ):wordKFB (SC.of F) F n=F.wordKF n:=by
  unfold wordKFB FL.wordKF
  simp only [wordCB_eq F h]
  rfl
def wordE3B (C:SC) (F:FL) (n:ℕ):ℕ × ℕ × ℕ :=
  match F.ownerF .E n with
  | some b =>
    let B:=F.bl.getD b default
    let off:=n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => (wordCB C F b .E n s (off / B.twE) 0,wordCB C F b .E n s (off / B.twE) 1,
        wordCB C F b .E n s (off / B.twE) 2)
    | .load args =>
      let j:=unflat B.dims (off / B.twE)
      (wordKFB C F ((args.getD 0 default).at j),wordKFB C F ((args.getD 1 default).at j),
        wordKFB C F ((args.getD 2 default).at j))
    | .alias _ => (0,0,0)
  | none => (F.wordD .E n 0,F.wordD .E n 1,F.wordD .E n 2)
theorem wordE3B_eq (F:FL) (h:(SC.of F).okB=true) (n:ℕ):wordE3B (SC.of F) F n=F.wordE3 n:=by
  unfold wordE3B FL.wordE3
  simp only [wordCB_eq F h,wordKFB_eq F h]
  rfl
def cellEntsFB (C:SC) (F:FL) (τ:Ty) (n:ℕ) (w:FE):List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one,w * FE.ofK v)]
    | none => [(wordKFB C F n,w)]
  | .E =>
    let ws:=wordE3B C F n
    let wy:=w * FE.y
    [(ws.1,w),(ws.2.1,wy),(ws.2.2,wy * FE.y)]
theorem cellEntsFB_eq (F:FL) (h:(SC.of F).okB=true) (τ:Ty) (n:ℕ) (w:FE) :
    cellEntsFB (SC.of F) F τ n w=F.cellEntsF τ n w:=by
  unfold cellEntsFB FL.cellEntsF
  simp only [wordKFB_eq F h,wordE3B_eq F h]
  rfl
def rowEntsB (C:SC) (G:FLF) (b t jf:ℕ):List Ent :=
  let F:=G.F
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => slotRB C F b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    cellEntsFB C F a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=cellEntsFB C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one,FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []
theorem rowEntsB_eq (G:FLF) (h:(SC.of G.F).okB=true) (b t jf:ℕ) :
    rowEntsB (SC.of G.F) G b t jf=G.rowEnts b t jf:=by
  unfold rowEntsB FLF.rowEnts
  simp only [slotRB_eq G.F h,cellEntsFB_eq G.F h]
  rfl
def rowEntsXB (C:SC) (G:FLF) (b t jf:ℕ):List Ent :=
  let F:=G.F
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => slotRB C F b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    cellEntsFB C F a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=cellEntsFB C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1:List (ℕ × FE):=cellEntsFB C F .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => rowEntsB C G b t jf
theorem rowEntsXB_eq (G:FLF) (h:(SC.of G.F).okB=true) (b t jf:ℕ) :
    rowEntsXB (SC.of G.F) G b t jf=G.rowEntsX b t jf:=by
  unfold rowEntsXB FLF.rowEntsX
  simp only [slotRB_eq G.F h,cellEntsFB_eq G.F h,rowEntsB_eq G h]
  rfl
def auxEntsB (C:SC) (G:FLF) (k r j:ℕ):List Ent :=
  let F:=G.F
  let x:=slotRB C F (F.bl.size + k) r j
  ((F.lay.aux.getD k default).rows.getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j,e.2.2)]
      | .cell a => cellEntsFB C F a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one,e.2.2)])
theorem auxEntsB_eq (G:FLF) (h:(SC.of G.F).okB=true) (k r j:ℕ) :
    auxEntsB (SC.of G.F) G k r j=G.auxEnts k r j:=by
  unfold auxEntsB FLF.auxEnts
  simp only [slotRB_eq G.F h,cellEntsFB_eq G.F h]
  rfl
end Lvm.Typed.K
end

-- Lvm6FLA.lean
section
set_option autoImplicit false
namespace Lvm.Typed.K
open Lvm.Loop
structure AC where
  chK:Array (Array RChunk)
  chE:Array (Array RChunk)
  aux:Array (Array ARow)
def AC.of (F:FL):AC :=
  ⟨F.bl.map fun B ↦ B.chK.toArray,F.bl.map fun B ↦ B.chE.toArray,F.lay.aux.toArray.map fun A ↦ A.rows.toArray⟩
theorem getD_toArray {α:Type} [Inhabited α] (l:List α) (i:ℕ):l.toArray.getD i default=l.getD i default:=by
  simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
theorem getD_map_toArray {β γ:Type} [Inhabited β] [Inhabited γ] (A:Array β) (g:β→List γ) (hg:g default=[])
    (b:ℕ):(A.map fun x ↦ (g x).toArray).getD b #[]=(g (A.getD b default)).toArray:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases A[b]? <;> simp [hg]
theorem chA_getD (F:FL) (τ:Ty) (b i:ℕ) :
    ((match τ with | .K => (AC.of F).chK | .E => (AC.of F).chE).getD b #[]).getD i default =
      ((F.bl.getD b default).ch τ).getD i default:=by
  cases τ
  · show ((F.bl.map fun B ↦ B.chK.toArray).getD b #[]).getD i default=_
    rw [getD_map_toArray F.bl BLay.chK rfl,getD_toArray]; rfl
  · show ((F.bl.map fun B ↦ B.chE.toArray).getD b #[]).getD i default=_
    rw [getD_map_toArray F.bl BLay.chE rfl,getD_toArray]; rfl
theorem auxA_getD (F:FL) (k r:ℕ) :
    ((AC.of F).aux.getD k #[]).getD r default=((F.lay.aux.getD k default).rows.getD r default):=by
  show ((F.lay.aux.toArray.map fun A ↦ A.rows.toArray).getD k #[]).getD r default=_
  rw [getD_map_toArray F.lay.aux.toArray ABlk.rows rfl,getD_toArray,getD_toArray]
def chainB:List (ℕ × ℕ × ℕ)→Bool
  | x :: y :: l => decide (x.1≤x.2.1) && decide (x.2.1≤y.1) && chainB (y :: l)
  | [x] => decide (x.1≤x.2.1)
  | [] => true
theorem chainB_wf {x:ℕ × ℕ × ℕ} {l:List (ℕ × ℕ × ℕ)} (h:chainB (x :: l)=true):x.1≤x.2.1:=by
  cases l with
  | nil => simpa [chainB] using h
  | cons y l => simp only [chainB,Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1.1
theorem chainB_tail {x:ℕ × ℕ × ℕ} {l:List (ℕ × ℕ × ℕ)} (h:chainB (x :: l)=true):chainB l=true:=by
  cases l with
  | nil => rfl
  | cons y l => simp only [chainB,Bool.and_eq_true] at h; exact h.2
theorem chainB_head : ∀ (x:ℕ × ℕ × ℕ) (l:List (ℕ × ℕ × ℕ)),chainB (x :: l)=true → ∀ z∈l,x.2.1≤z.1
  | _,[],_,_,hz => by simp at hz
  | x,y :: l,h,z,hz => by
    have h':=h
    simp only [chainB,Bool.and_eq_true,decide_eq_true_eq] at h'
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h'.1.2
    · exact h'.1.2.trans ((chainB_wf h'.2).trans (chainB_head y l h'.2 z hz))
theorem chainB_pairwise : ∀ l:List (ℕ × ℕ × ℕ),chainB l=true→l.Pairwise fun x y ↦ x.2.1≤y.1
  | [],_ => List.Pairwise.nil
  | x :: l,h => List.Pairwise.cons (chainB_head x l h) (chainB_pairwise l (chainB_tail h))
def sortedL (a:Array (ℕ × ℕ × ℕ)):Bool:=chainB a.toList
theorem sortedL_sortedB (a:Array (ℕ × ℕ × ℕ)) (h:sortedL a=true):sortedB a=true:=by
  unfold sortedB
  exact decide_eq_true (chainB_pairwise _ h)
def SC.okBL (C:SC):Bool:=C.xt.all sortedL && C.kt.all sortedL && C.et.all sortedL
theorem all_sortedL {A:Array (Array (ℕ × ℕ × ℕ))} (h:A.all sortedL=true):A.all sortedB=true:=by
  rw [Array.all_eq_true] at h ⊢
  exact fun i hi ↦ sortedL_sortedB _ (h i hi)
theorem SC.okBL_okB {C:SC} (h:C.okBL=true):C.okB=true:=by
  simp only [SC.okBL,SC.okB,Bool.and_eq_true] at h ⊢
  exact ⟨⟨all_sortedL h.1.1,all_sortedL h.1.2⟩,all_sortedL h.2⟩
def slotRA (C:SC) (F:FL) (b r jf:ℕ):ℕ :=
  match bsI (C.xt.getD b #[]) r with
  | some i =>
    let c:=(F.xch.getD b #[]).getD i default
    c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0
theorem slotRA_eq (C:SC) (F:FL) (b r jf:ℕ):slotRA C F b r jf=slotRB C F b r jf:=by
  unfold slotRA slotRB
  simp only [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,Array.getElem?_toList]
def slotWordA (A:AC) (C:SC) (F:FL) (b:ℕ) (τ:Ty) (s jf m:ℕ):ℕ :=
  let B:=F.bl.getD b default
  match bsI ((match τ with | .K => C.kt | .E => C.et).getD b #[]) s with
  | some i =>
    let c:=((match τ with | .K => A.chK | .E => A.chE).getD b #[]).getD i default
    c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0
theorem slotWordA_eq (C:SC) (F:FL) (b:ℕ) (τ:Ty) (s jf m:ℕ) :
    slotWordA (AC.of F) C F b τ s jf m=slotWordB C F b τ s jf m:=by
  unfold slotWordA slotWordB
  simp only [chA_getD]
def wordCA (A:AC) (C:SC) (F:FL) (b:ℕ) (τ:Ty) (n s jf m:ℕ):ℕ :=
  match F.dreg τ n with
  | some d => d.word n m
  | none => slotWordA A C F b τ s jf m
theorem wordCA_eq (C:SC) (F:FL) (b:ℕ) (τ:Ty) (n s jf m:ℕ) :
    wordCA (AC.of F) C F b τ n s jf m=wordCB C F b τ n s jf m:=by
  unfold wordCA wordCB
  simp only [slotWordA_eq]
def wordKFA (A:AC) (C:SC) (F:FL) (n:ℕ):ℕ :=
  match F.ownerF .K n with
  | some b =>
    let B:=F.bl.getD b default
    let off:=n - B.stK
    match (F.srcKA.getD b #[]).getD (off % B.twK) default with
    | .slot s => wordCA A C F b .K n s (off / B.twK) 0
    | .alias tgt => F.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => F.wordD .K n 0
theorem wordKFA_eq (C:SC) (F:FL) (n:ℕ):wordKFA (AC.of F) C F n=wordKFB C F n:=by
  unfold wordKFA wordKFB
  simp only [wordCA_eq]
def wordE3A (A:AC) (C:SC) (F:FL) (n:ℕ):ℕ × ℕ × ℕ :=
  match F.ownerF .E n with
  | some b =>
    let B:=F.bl.getD b default
    let off:=n - B.stE
    match (F.srcEA.getD b #[]).getD (off % B.twE) default with
    | .slot s => (wordCA A C F b .E n s (off / B.twE) 0,wordCA A C F b .E n s (off / B.twE) 1,
        wordCA A C F b .E n s (off / B.twE) 2)
    | .load args =>
      let j:=unflat B.dims (off / B.twE)
      (wordKFA A C F ((args.getD 0 default).at j),wordKFA A C F ((args.getD 1 default).at j),
        wordKFA A C F ((args.getD 2 default).at j))
    | .alias _ => (0,0,0)
  | none => (F.wordD .E n 0,F.wordD .E n 1,F.wordD .E n 2)
theorem wordE3A_eq (C:SC) (F:FL) (n:ℕ):wordE3A (AC.of F) C F n=wordE3B C F n:=by
  unfold wordE3A wordE3B
  simp only [wordCA_eq,wordKFA_eq]
def cellEntsFA (A:AC) (C:SC) (F:FL) (τ:Ty) (n:ℕ) (w:FE):List (ℕ × FE) :=
  match τ with
  | .K => match F.cst n with
    | some v => [(F.lay.one,w * FE.ofK v)]
    | none => [(wordKFA A C F n,w)]
  | .E =>
    let ws:=wordE3A A C F n
    let wy:=w * FE.y
    [(ws.1,w),(ws.2.1,wy),(ws.2.2,wy * FE.y)]
theorem cellEntsFA_eq (C:SC) (F:FL) (τ:Ty) (n:ℕ) (w:FE) :
    cellEntsFA (AC.of F) C F τ n w=cellEntsFB C F τ n w:=by
  unfold cellEntsFA cellEntsFB
  simp only [wordKFA_eq,wordE3A_eq]
def rowEntsA (A:AC) (C:SC) (G:FLF) (b t jf:ℕ):List Ent :=
  let F:=G.F
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => slotRA C F b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    cellEntsFA A C F a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  match row.op with
  | .muladd => tagE 0 x (arg 0 1) ++ tagE 1 x (arg 1 1) ++ tagE 2 x (arg 2 1) ++ tagE 3 x res
  | .lin k k' => tagE 2 x (arg 0 1 ++ arg 1 (FE.ofK k) ++ [(F.lay.one,FE.ofK k')]) ++ tagE 3 x res
  | .assert0 => tagE 0 x (arg 1 1) ++ tagE 1 x (arg 0 1)
  | .fixmul => tagE 2 x (arg 0 (FE.ofK (F.Q.fixMat j)) ++ arg 1 1) ++ tagE 3 x res
  | _ => []
theorem rowEntsA_eq (C:SC) (G:FLF) (b t jf:ℕ) :
    rowEntsA (AC.of G.F) C G b t jf=rowEntsB C G b t jf:=by
  unfold rowEntsA rowEntsB
  simp only [cellEntsFA_eq,slotRA_eq]
def rowEntsXA (A:AC) (C:SC) (G:FLF) (b t jf:ℕ):List Ent :=
  let F:=G.F
  let Bq:=F.qb.getD b default
  let row:=(F.tpls.getD b #[]).getD t default
  let j:=unflat Bq.dims jf
  let x:=match (F.crA.getD b #[]).getD t none with
    | some r => slotRA C F b r jf
    | none => 0
  let arg (k:ℕ) (w:FE):List (ℕ × FE) :=
    let a:=row.args.getD k default
    cellEntsFA A C F a.ty (a.at j) w
  let ck:=F.stK.getD b 0 + G.twK.getD b 0 * jf + (F.rkK.getD b #[]).getD t 0
  let ce:=F.stE.getD b 0 + G.twE.getD b 0 * jf + (F.rkE.getD b #[]).getD t 0
  let res:List (ℕ × FE):=cellEntsFA A C F row.ty (match row.ty with | .K => ck | .E => ce) 1
  let res1:List (ℕ × FE):=cellEntsFA A C F .K (ck + 1) 1
  match row.op with
  | .e2 .mul false =>
      tagE 0 x (arg 0 1) ++ tagE 4 x (arg 1 1) ++ tagE 1 x (arg 2 1) ++ tagE 5 x (arg 3 1) ++
      tagE 2 x (arg 4 1) ++ tagE 6 x (arg 5 1) ++ tagE 3 x res ++ tagE 7 x res1
  | .e2 (.lin k k₀ k₁) false =>
      tagE 2 x (arg 0 1 ++ arg 2 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₀)]) ++
      tagE 6 x (arg 1 1 ++ arg 3 (FE.ofK k) ++ [(F.lay.one,FE.ofK k₁)]) ++
      tagE 3 x res ++ tagE 7 x res1
  | .e2 _ true => []
  | _ => rowEntsA A C G b t jf
theorem rowEntsXA_eq (C:SC) (G:FLF) (b t jf:ℕ) :
    rowEntsXA (AC.of G.F) C G b t jf=rowEntsXB C G b t jf:=by
  unfold rowEntsXA rowEntsXB
  simp only [cellEntsFA_eq,rowEntsA_eq,slotRA_eq]
def auxEntsA (A:AC) (C:SC) (G:FLF) (k r j:ℕ):List Ent :=
  let F:=G.F
  let x:=slotRA C F (F.bl.size + k) r j
  ((A.aux.getD k #[]).getD r default).ops.flatMap fun e ↦
    tagE e.1 x (match e.2.1 with
      | .word base stride => [(base + stride * j,e.2.2)]
      | .cell a => cellEntsFA A C F a.ty (a.at [j]) e.2.2
      | .one => [(F.lay.one,e.2.2)])
theorem auxEntsA_eq (C:SC) (G:FLF) (k r j:ℕ) :
    auxEntsA (AC.of G.F) C G k r j=auxEntsB C G k r j:=by
  unfold auxEntsA auxEntsB
  simp only [cellEntsFA_eq,auxA_getD,slotRA_eq]
end Lvm.Typed.K
end
