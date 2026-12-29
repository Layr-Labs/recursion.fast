import LvmXDec
import LvmXLoop
import LvmXAgree
import LvmXNtt3
import LvmXNtt4
import LvmXCopy
import LvmXRead2

-- LvmXInterp4.lean
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXLag.lean@8bff272b (section G6_FRXBaryTop:
-- `sBody_sem`, `BaryLay`, `cell_ne`, `sValM`, `sLoop_sem`, `baryIR_sem`, `baryIR_interp`) for lvm
-- (WP-13b): FR's two-word `F` re-targeted to `K = BF64`; FR's `alphaIR` call for `D(s)` is replaced
-- by the target index word itself (`ptK s`), FR's `djIR` table by the list `J` (`ptK J_t`).


section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXBaryDefs.lean@8bff272b (section
-- G6_FRXBaryDefs) for lvm (WP-13b): FR's two-word field `F` re-targeted to lvm's one-word
-- `K = BF64`; namespace `FR.X` → `Lvm.X`; FR's `djIR`/`alphaIR` phases dropped (`ptK j` is the word `j`).
/-!
# The barycentric interpolation over `K`: the pure form and the program
`interpF ptK J y s` (`LvmXEnc`) is the Lagrange interpolation of `y` on the points `ptK J` at
`ptK s`. The machine computes it in barycentric form (FR's `FRXBaryDefs`):
* off `J`: `interpF ptK J y s = ℓ(s) · Σ_{i ∈ J} y i · w_i · (ptK s − ptK i)⁻¹`, with
  `ℓ(s) = Π_{m ∈ J} (ptK s − ptK m)` and `w_i = (Π_{m ∈ J∖i} (ptK i − ptK m))⁻¹`
  (`interpF_bary`);
* on `J`: `interpF ptK J y s = y s` (`interpF_self`).
The machine tells the two apart by `ℓ(s) = 0` (`ptK` is injective below `2^15`). With `J` the list
`Jl = J₀ … J_{k−1}`, the machine's value is `baryValK` and **`baryValK_eq`** proves it is
`interpF ptK Jl.toFinset y s` for `s < 2^15`.
## The port from FR
FR's `F = GF(2^128)` takes two words; lvm's `K` element is one word (`rdK`), so FR's `ldF`/`stF`
are `.load`/`.store`, `addF` is one `xor`, `mulF`/`invF` are `mulK`/`invK`, and every table has
stride 1. The domain point of position `j` is the word `j` itself (`ptK j = wK (toWord j)`), so
FR's table `DJ` (`djIR`, the `alphaIR` call on the basis table) and the `alphaIR` call computing
`D(s)` in `sBody` disappear: `J_t` is read from `jb + t` as the `K` element, and the target index
word `s` is `ptK s`. FR's registers `216 …` are kept (each `F` pair's first word).
## The program (`baryIR k C jb wb eb cb cs ob`)
A coordinate `c < C` of position `j` is the `K` element at `cb + cs·j + c`. Phases:
1. `wtIR`: `W[t] := (Π_{m ≠ t} (J_t + J_m))⁻¹` at `wb + t`;
2. per target `s < k` (`sBody`): `E[t] := W[t] · (ptK s + J_t)⁻¹` at `eb + t` and
   `ℓ := Π_t (ptK s + J_t)`; per coordinate `c`: `acc := Σ_t y_c(J_t) E[t]` (registers only),
   then `out[c][s] := (ℓ = 0 ? y_c(s) : ℓ · acc)` at `ob + k·c + s`.
`cost_baryIR`: `25 + 1106 k + 49 k C + 1118 k² + 44 k² C` (FR: `38 + 2487 k + 108 k C +
1363 k² + 106 k² C`); at lvm's `k = 2^13`, `C = 64`: `264 041 021 465 ≈ 2^37.94`
(`cost_baryIR_lvm`).
-/
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
def djK (Jl:List ℕ) (t:ℕ):BF64:=ptK (Jl.getD t 0)
def wgtK (Jl:List ℕ) (k t:ℕ):BF64 :=
  (∏ m∈range k,if m=t then 1 else djK Jl t + djK Jl m)⁻¹
def ellK (Jl:List ℕ) (k s:ℕ):BF64 := ∏ t∈range k,(ptK s + djK Jl t)
def eAtK (Jl:List ℕ) (k s t:ℕ):BF64:=wgtK Jl k t * (ptK s + djK Jl t)⁻¹
def baryValK (Jl:List ℕ) (k s:ℕ) (y:ℕ→BF64):BF64 :=
  if ellK Jl k s=0 then y s else ellK Jl k s * ∑ t∈range k,y (Jl.getD t 0) * eAtK Jl k s t
theorem toFinset_eq_imageB (Jl:List ℕ) :
    Jl.toFinset=(range Jl.length).image (fun t => Jl.getD t 0):=by
  ext x
  simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_range,List.mem_iff_getElem]
  constructor
  · rintro ⟨t,ht,rfl⟩; exact ⟨t,ht,by rw [List.getD_eq_getElem]⟩
  · rintro ⟨t,ht,rfl⟩; exact ⟨t,ht,by rw [List.getD_eq_getElem]⟩
theorem getD_injOnB {Jl:List ℕ} (hnd:Jl.Nodup) :
    Set.InjOn (fun t => Jl.getD t 0) (range Jl.length:Set ℕ):=fun a ha b hb h => by
  simp only [coe_range,Set.mem_Iio] at ha hb
  simp only [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb] at h
  exact (hnd.getElem_inj_iff).1 h
theorem prod_toFinsetB {Jl:List ℕ} (hnd:Jl.Nodup) (f:ℕ→BF64) :
    ∏ m∈Jl.toFinset,f m = ∏ t∈range Jl.length,f (Jl.getD t 0):=by
  rw [toFinset_eq_imageB,Finset.prod_image (getD_injOnB hnd)]
theorem sum_toFinsetB {Jl:List ℕ} (hnd:Jl.Nodup) (f:ℕ→BF64) :
    ∑ m∈Jl.toFinset,f m = ∑ t∈range Jl.length,f (Jl.getD t 0):=by
  rw [toFinset_eq_imageB,Finset.sum_image (getD_injOnB hnd)]
theorem prod_erase_iteB {J:Finset ℕ} {i:ℕ} (hi:i∈J) (f:ℕ→BF64) :
    ∏ m∈J.erase i,f m = ∏ m∈J,if m=i then 1 else f m:=by
  rw [← Finset.mul_prod_erase J _ hi,if_pos rfl,one_mul]
  exact Finset.prod_congr rfl fun m hm => by rw [if_neg (Finset.mem_erase.1 hm).1]
                         def fDs:ℕ:=216
            def fLp:ℕ:=218
                      def fDd:ℕ:=220
                    def fIv:ℕ:=222
               def fEt:ℕ:=224
                  def fPr:ℕ:=226
                       def fY:ℕ:=228
                        def fAc:ℕ:=230
                         def fX:ℕ:=232
            def bT:ℕ:=236
            def bM:ℕ:=237
            def bS:ℕ:=238
            def bCi:ℕ:=239
                   def bA:ℕ:=240
                         def bJ:ℕ:=242
                         def bK:ℕ:=243
               def bZ:ℕ:=244
                                 def bC1:ℕ:=245
                  def bN1:ℕ:=246
                                  def bC2:ℕ:=247
                  def bN2:ℕ:=248
                                 def bC3:ℕ:=249
                  def bN3:ℕ:=250
def addrPs (d i b m:ℕ):List Prim :=
  [.const bK (toWord m),.op .mul d i bK,.const bK (toWord b),.op .add d d bK]
def addr1Ps (d i b:ℕ):List Prim:=[.const bK (toWord b),.op .add d i bK]
def wInner (jb:ℕ):XIR :=
  .seq (.blk (addr1Ps bA bM jb)) (.seq (.load fX bA)
    (.seq (.blk [.op .xor fDd fDs fX,.op .eq bZ bM bT])
      (.seq (.ite bZ (.blk []) (mulK fPr fPr fDd)) (.blk [.op .add bM bM cOne]))))
def wtBody (k jb wb:ℕ):XIR :=
  .seq (.blk (addr1Ps bA bT jb)) (.seq (.load fDs bA)
    (.seq (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)])
      (.seq (.loopK bC2 bN2 (toWord k) (wInner jb)) (.seq (invK fIv fPr)
        (.seq (.blk (addr1Ps bA bT wb)) (.seq (.store bA fIv) (.blk [.op .add bT bT cOne])))))))
def wtIR (k jb wb:ℕ):XIR :=
  .seq (.blk [.const bT 0,.const bN1 (toWord k)]) (.loopK bC1 bN1 (toWord k) (wtBody k jb wb))
def eBody (jb wb eb:ℕ):XIR :=
  .seq (.blk (addr1Ps bA bT jb)) (.seq (.load fX bA) (.seq (.blk [.op .xor fDd fDs fX])
    (.seq (mulK fLp fLp fDd) (.seq (invK fIv fDd) (.seq (.blk (addr1Ps bA bT wb))
      (.seq (.load fX bA) (.seq (mulK fEt fX fIv) (.seq (.blk (addr1Ps bA bT eb))
        (.seq (.store bA fEt) (.blk [.op .add bT bT cOne]))))))))))
def aBody (jb eb cb cs:ℕ):XIR :=
  .seq (.blk (addr1Ps bA bT jb)) (.seq (.load bJ bA)
    (.seq (.blk (addrPs bJ bJ cb cs ++ [.op .add bJ bJ bCi])) (.seq (.load fY bJ)
      (.seq (.blk (addr1Ps bA bT eb)) (.seq (.load fX bA) (.seq (mulK fPr fY fX)
        (.blk [.op .xor fAc fAc fPr,.op .add bT bT cOne])))))))
def yIR (cb cs:ℕ):XIR :=
  .seq (.blk (addrPs bA bS cb cs ++ [.op .add bA bA bCi])) (.load fAc bA)
def cBody (k jb eb cb cs ob:ℕ):XIR :=
  .seq (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)])
    (.seq (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs))
      (.seq (.ite bZ (yIR cb cs) (mulK fAc fLp fAc))
        (.seq (.blk (addrPs bA bCi ob k ++ [.op .add bA bA bS]))
          (.seq (.store bA fAc) (.blk [.op .add bCi bCi cOne])))))
def sBody (k C jb wb eb cb cs ob:ℕ):XIR :=
  .seq (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,.const bN2 (toWord k)])
    (.seq (.loopK bC2 bN2 (toWord k) (eBody jb wb eb))
      (.seq (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,.const bN2 (toWord C)])
        (.seq (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob))
          (.blk [.op .add bS bS cOne]))))
def baryIR (k C jb wb eb cb cs ob:ℕ):XIR :=
  .seq (wtIR k jb wb) (.seq (.blk [.const bS 0,.const bN1 (toWord k)])
    (.loopK bC1 bN1 (toWord k) (sBody k C jb wb eb cb cs ob)))
theorem bnw_mulK {d a b i:ℕ} (h1:i≠d) (h3:9≤ i):Writes (mulK d a b) i↔False :=
  ⟨fun ⟨p,hp,he⟩ => by have:=mulKC_dst d a b p hp; omega,False.elim⟩
theorem bnw_invK {d a i:ℕ} (h1:i≠d) (h3:12≤ i):Writes (invK d a) i↔False :=
  ⟨fun ⟨p,hp,he⟩ => by have:=invKC_dst d a p hp; omega,False.elim⟩
theorem wfK_mul {d a b:ℕ} (h:4≤d):WF (mulK d a b)↔True:=iff_true_intro (wf_mulK d a b h)
theorem wfK_inv {d a:ℕ} (h:4≤d):WF (invK d a)↔True:=iff_true_intro (wf_invK d a h)
theorem wf_baryIR (k C jb wb eb cb cs ob:ℕ):WF (baryIR k C jb wb eb cb cs ob):=by
  simp [baryIR,wtIR,wtBody,wInner,sBody,eBody,cBody,aBody,yIR,addrPs,addr1Ps,WF,
    Writes,Prim.dst,bnw_mulK,bnw_invK,wfK_mul,wfK_inv,fDs,fLp,fDd,fIv,fEt,fPr,fY,
    fAc,fX,bT,bM,bS,bCi,bA,bJ,bK,bZ,bC1,bN1,bC2,bN2,bC3,bN3,cTmp,regs]
theorem noLoopT_baryIR (k C jb wb eb cb cs ob:ℕ):NoLoopT (baryIR k C jb wb eb cb cs ob):=by
  simp [baryIR,wtIR,wtBody,wInner,sBody,eBody,cBody,aBody,yIR,mulK,invK,NoLoopT]
theorem outs_baryIR (k C jb wb eb cb cs ob t:ℕ):outs (baryIR k C jb wb eb cb cs ob) t=0:=by
  simp [baryIR,wtIR,wtBody,wInner,sBody,eBody,cBody,aBody,yIR,mulK,invK,outs]
theorem cost_baryIR (k C jb wb eb cb cs ob t:ℕ) (hk:k < 2 ^ 64) (hC:C < 2 ^ 64) :
    cost (baryIR k C jb wb eb cb cs ob) t =
      25 + 1106 * k + 49 * k * C + 1118 * k ^ 2 + 44 * k ^ 2 * C:=by
  have e1:(toWord k).toNat=k:=toNat_toWord hk
  have e2:(toWord C).toNat=C:=toNat_toWord hC
  simp only [baryIR,wtIR,wtBody,wInner,sBody,eBody,cBody,aBody,yIR,addrPs,addr1Ps,
    cost,cost_mulK,cost_invK,blkSteps,List.length_cons,List.length_nil,List.length_append,
    e1,e2]
  norm_num
  ring
theorem cost_baryIR_lvm (jb wb eb cb cs ob t:ℕ) :
    cost (baryIR (2 ^ 13) 64 jb wb eb cb cs ob) t=264041021465:=by
  rw [cost_baryIR _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
  norm_num
end Lvm.X
end
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXBary.lean@8bff272b (helpers, `wInner_sem` …
-- `wtIR_sem`, `eBody_sem`, `eLoop_sem`) for lvm (WP-13b): FR's two-word `F` re-targeted to `K = BF64`;
-- FR's `djIR` (the table `D(J_t)`) is dropped: `J_t`'s word is its domain point (`ptK`).
namespace Lvm.X
open RecursionFast Finset
attribute [local irreducible] entryK storeM
theorem rdK_congrB {M M':Mem} {a a':ℕ} (h:rd M a=rd M' a'):rdK M a=rdK M' a':=by
  rw [rdK,rdK,h]
theorem wK_eq_zero (w:Word):wK w=0↔w=0:=by
  constructor
  · intro h; exact congrArg BF64.toBitVec h
  · rintro rfl; rfl
theorem sem_blk_append (I:Array Word) (ps qs:List Prim) (s:St) :
    semXIR I (.blk (ps ++ qs)) s=semXIR I (.blk qs) (semXIR I (.blk ps) s):=by
  simp only [semXIR,runPrims_append]
theorem addr_sem (I:Array Word) (s:St) (hM:Inv s.M) {d i b m x:ℕ} (hd:d < regs)
    (hd4:4≤d) (hdK:d≠bK) (hi:i≠bK) (hx:rd s.M i=toWord x) :
    rd (semXIR I (.blk (addrPs d i b m)) s).M d=toWord (b + m * x) ∧
    (∀ j,j≠d→j≠bK→ rd (semXIR I (.blk (addrPs d i b m)) s).M j=rd s.M j) ∧
    Inv (semXIR I (.blk (addrPs d i b m)) s).M:=by
  have hs:=hM.1
  have hK:bK < s.M.size:=by simp only [regs] at hs; simp only [bK]; (clear * - hs; omega)
  have hd':d < s.M.size:=by simp only [regs] at hs hd; (clear * - hd hd4 hs; omega)
  rw [sem_blk]
  refine ⟨?_,fun j h1 h2 => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by
    simp only [addrPs,List.mem_cons,List.mem_nil_iff,or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - h2 h1; omega)) _,
    inv_runPrims (by
      simp only [addrPs,List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst,bK] <;> omega) hM⟩
  simp only [addrPs,runPrims,List.foldl,Prim.run]
  simp (disch:=first | exact hdK | exact hdK.symm | exact hi.symm | exact hK | exact hd' |
    (simp only [size_set]; first | exact hd' | exact hK)) only [rd_set_self,rd_set_ne,hx]
  rw [mul_toWord,add_toWord,Nat.add_comm,Nat.mul_comm]
theorem addr1_sem (I:Array Word) (s:St) (hM:Inv s.M) {d i b x:ℕ} (hd:d < regs)
    (hd4:4≤d) (_hdK:d≠bK) (hi:i≠bK) (hx:rd s.M i=toWord x) :
    rd (semXIR I (.blk (addr1Ps d i b)) s).M d=toWord (b + x) ∧
    (∀ j,j≠d→j≠bK→ rd (semXIR I (.blk (addr1Ps d i b)) s).M j=rd s.M j) ∧
    Inv (semXIR I (.blk (addr1Ps d i b)) s).M:=by
  have hs:=hM.1
  have hK:bK < s.M.size:=by simp only [regs] at hs; simp only [bK]; (clear * - hs; omega)
  have hd':d < s.M.size:=by simp only [regs] at hs hd; (clear * - hd hd4 hs; omega)
  rw [sem_blk]
  refine ⟨?_,fun j h1 h2 => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by
    simp only [addr1Ps,List.mem_cons,List.mem_nil_iff,or_false]
    rintro p (rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - h2 h1; omega)) _,
    inv_runPrims (by
      simp only [addr1Ps,List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl) <;> simp only [Prim.dst,bK] <;> omega) hM⟩
  simp only [addr1Ps,runPrims,List.foldl,Prim.run]
  simp (disch:=first | exact hi.symm | exact hK | exact hd' |
    (simp only [size_set]; first | exact hd' | exact hK)) only [rd_set_self,rd_set_ne,hx]
  rw [add_toWord,Nat.add_comm]
theorem bInc_sem (I:Array Word) (s:St) (hM:Inv s.M) {r x:ℕ} (hr:r < regs)
    (hr4:4≤r) (hx:rd s.M r=toWord x) :
    rd (semXIR I (.blk [.op .add r r cOne]) s).M r=toWord (x + 1) ∧
    (∀ i,i≠r→ rd (semXIR I (.blk [.op .add r r cOne]) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk [.op .add r r cOne]) s).M:=by
  have hs:=hM.1
  have h1:rd s.M cOne=1:=hM.2 0 (by decide)
  rw [sem_blk]
  refine ⟨?_,fun i hi => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hi) _,
    inv_runPrims (by simp [Prim.dst]; exact hr4) hM⟩
  simp only [runPrims,List.foldl,Prim.run]
  rw [rd_set_self (by simp only [regs] at hs hr; (clear * - hr hr4 hs; omega)),hx,h1,add_one_toWord]
theorem bAdd_sem (I:Array Word) (s:St) (hM:Inv s.M) {d r x y:ℕ} (hd:d < regs)
    (hd4:4≤d) (hx:rd s.M d=toWord x) (hy:rd s.M r=toWord y) :
    rd (semXIR I (.blk [.op .add d d r]) s).M d=toWord (x + y) ∧
    (∀ j,j≠d→ rd (semXIR I (.blk [.op .add d d r]) s).M j=rd s.M j) ∧
    Inv (semXIR I (.blk [.op .add d d r]) s).M:=by
  have hs:=hM.1
  rw [sem_blk]
  refine ⟨?_,fun j hj => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by simp [Prim.dst]; exact Ne.symm hj) _,
    inv_runPrims (by simp [Prim.dst]; exact hd4) hM⟩
  simp only [runPrims,List.foldl,Prim.run]
  rw [rd_set_self (by simp only [regs] at hs hd; (clear * - hd hd4 hs; omega)),hx,hy,add_toWord]
theorem frK_mul {I:Array Word} {s:St} {d a b r:ℕ} (h0:9≤r) (h1:r≠d) :
    rd (semXIR I (mulK d a b) s).M r=rd s.M r:=by
  rw [mulK,sem_blk]; exact mulKC_frame _ _ _ (.inr h0) h1 _
theorem frK_inv {I:Array Word} {s:St} {d a r:ℕ} (h0:12≤r) (h1:r≠d) :
    rd (semXIR I (invK d a) s).M r=rd s.M r:=by
  rw [invK,sem_blk]; exact invKC_frame _ _ (.inr h0) h1 _
theorem lo_mulK {d a b:ℕ} (h:d < regs):Lo (mulK d a b):=fun p hp => by
  have:=mulKC_dst d a b p hp; simp only [regs] at h ⊢; (clear * - h this; omega)
theorem lo_wInner (jb:ℕ):Lo (wInner jb):=by
  simp [wInner,addr1Ps,Lo,Prim.dst,bA,bK,fX,fDd,bZ,bM,fPr,regs]
  exact lo_mulK (by decide)
theorem wInner_sem (I:Array Word) (s:St) (hM:Inv s.M) {jb m t:ℕ} {dt:BF64}
    (hjb:regs≤jb) (hm:m < 2 ^ 64) (ht:t < 2 ^ 64) (hjb2:jb + m < 2 ^ 64)
    (hBm:rd s.M bM=toWord m) (hBt:rd s.M bT=toWord t) (hDs:rdK s.M fDs=dt) :
    rdK (semXIR I (wInner jb) s).M fPr =
      rdK s.M fPr * (if m=t then 1 else dt + rdK s.M (jb + m)) ∧
    rd (semXIR I (wInner jb) s).M bM=toWord (m + 1) ∧
    rd (semXIR I (wInner jb) s).M bT=toWord t∧rdK (semXIR I (wInner jb) s).M fDs=dt ∧
    Inv (semXIR I (wInner jb) s).M:=by
  simp only [regs] at hjb
  rw [wInner]
  simp only [semXIR_seq]
  obtain ⟨a1,f1,hM1⟩:=addr1_sem I s hM (d:=bA) (i:=bM) (b:=jb) (by decide) (by decide)
    (by decide) (by decide) hBm
  generalize semXIR I (.blk (addr1Ps bA bM jb)) s=s1 at a1 f1 hM1
  obtain ⟨l2,f2,hM2⟩:=load_sem I s1 hM1 (d:=fX) (p:=bA) (x:=jb + m) (by decide)
    (by decide) a1 hjb2
  rw [f1 _ (by simp only [bA]; (clear * - hjb hm; omega)) (by simp only [bK]; (clear * - hjb hm; omega))] at l2
  generalize semXIR I (.load fX bA) s1=s2 at l2 f2 hM2
  have g2 : ∀ r,r≠fX→ r≠bA→ r≠bK→ rd s2.M r=rd s.M r:=fun r a b c =>
    (f2 r a).trans (f1 r b c)
  have hs2:=hM2.1
  have v3:rdK (semXIR I (.blk [.op .xor fDd fDs fX,.op .eq bZ bM bT]) s2).M fDd =
        dt + rdK s.M (jb + m) ∧
      rd (semXIR I (.blk [.op .xor fDd fDs fX,.op .eq bZ bM bT]) s2).M bZ =
        bW (decide (m=t)):=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_⟩
    · rw [rdK]
      simp (disch:=first | decide |
        ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs2))
        only [rd_set_self,rd_set_ne]
      rw [eval_xor,wK_xor,g2 fDs (by decide) (by decide) (by decide),l2]
      show rdK s.M fDs + rdK s.M (jb + m)=dt + rdK s.M (jb + m)
      rw [hDs]
    · simp (disch:=first | decide |
        ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs2))
        only [rd_set_self,rd_set_ne]
      rw [g2 bM (by decide) (by decide) (by decide),g2 bT (by decide) (by decide) (by decide),
        hBm,hBt,eqW_toWord hm ht]
  have f3 : ∀ r,r≠fDd→ r≠bZ →
      rd (semXIR I (.blk [.op .xor fDd fDs fX,.op .eq bZ bM bT]) s2).M r=rd s2.M r :=
    fun r a b => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - a b; omega)) _
  have hM3:=inv_sem I (P := .blk [.op .xor fDd fDs fX,.op .eq bZ bM bT]) (s:=s2)
    (by simp [WF,Prim.dst,fDd,bZ]) hM2
  generalize semXIR I (.blk [.op .xor fDd fDs fX,.op .eq bZ bM bT]) s2=s3 at v3 f3 hM3
  have ePr:rdK s3.M fPr=rdK s.M fPr :=
    rdK_congrB ((f3 _ (by decide) (by decide)).trans (g2 _ (by decide) (by decide) (by decide)))
  have p4:rdK (semXIR I (.ite bZ (.blk []) (mulK fPr fPr fDd)) s3).M fPr =
      rdK s.M fPr * (if m=t then 1 else dt + rdK s.M (jb + m)):=by
    rw [semXIR_ite,v3.2]
    by_cases hmt:m=t
    · rw [decide_eq_true hmt,if_neg bW_ne_zero,if_pos hmt,mul_one]; exact ePr
    · rw [decide_eq_false hmt,bW_false,if_pos rfl,if_neg hmt,
        mulK_sem hM3 (by decide) (by decide) (by decide) (by decide),ePr,v3.1]
  have f4 : ∀ r,9≤r→ r≠fPr →
      rd (semXIR I (.ite bZ (.blk []) (mulK fPr fPr fDd)) s3).M r=rd s3.M r:=fun r h0 h1 => by
    rw [semXIR_ite]
    split_ifs
    · exact frK_mul h0 h1
    · rfl
  have hM4:=inv_sem I (P := .ite bZ (.blk []) (mulK fPr fPr fDd)) (s:=s3)
    ⟨by simp [WF],wf_mulK _ _ _ (by decide)⟩ hM3
  generalize semXIR I (.ite bZ (.blk []) (mulK fPr fPr fDd)) s3=s4 at p4 f4 hM4
  have G4 : ∀ r,9≤r→ r≠fPr→ r≠fDd→ r≠bZ→ r≠fX→ r≠bA→ r≠bK →
      rd s4.M r=rd s.M r:=fun r h0 a b c d e f =>
    (f4 r h0 a).trans ((f3 r b c).trans (g2 r d e f))
  obtain ⟨i5,f5,hM5⟩:=bInc_sem I s4 hM4 (r:=bM) (x:=m) (by decide) (by decide)
    ((G4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hBm)
  refine ⟨?_,i5,?_,?_,hM5⟩
  · rw [rdK_congrB (f5 fPr (by decide)),p4]
  · rw [f5 _ (by decide),G4 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide),hBt]
  · rw [rdK_congrB ((f5 fDs (by decide)).trans (G4 _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))),hDs]
theorem wtBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {k jb wb t:ℕ} {G:ℕ→BF64}
    (hk:k < 2 ^ 64) (ht:t < k) (hjb:regs≤jb) (hwb:regs≤wb)
    (hjb2:jb + k < 2 ^ 64) (hwb2:wb + k < 2 ^ 64) (hsz:wb + k≤s.M.size)
    (hG : ∀ m < k,rdK s.M (jb + m)=G m) (hBt:rd s.M bT=toWord t) :
    rdK (semXIR I (wtBody k jb wb) s).M (wb + t) =
      (∏ m∈range k,if m=t then 1 else G t + G m)⁻¹ ∧
    rd (semXIR I (wtBody k jb wb) s).M bT=toWord (t + 1) ∧
    (∀ y,regs≤y→y≠wb + t→ rd (semXIR I (wtBody k jb wb) s).M y=rd s.M y) ∧
    Inv (semXIR I (wtBody k jb wb) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hjb hwb
  rw [wtBody]
  simp only [semXIR_seq]
  obtain ⟨a1,f1,hM1⟩:=addr1_sem I s hM (d:=bA) (i:=bT) (b:=jb) (by decide) (by decide)
    (by decide) (by decide) hBt
  have z1:=size_sem I (.blk (addr1Ps bA bT jb)) s
  generalize semXIR I (.blk (addr1Ps bA bT jb)) s=s1 at a1 f1 hM1 z1
  obtain ⟨l2,f2,hM2⟩:=load_sem I s1 hM1 (d:=fDs) (p:=bA) (x:=jb + t) (by decide)
    (by decide) a1 (by (clear * - ht hjb2; omega))
  have z2:=size_sem I (.load fDs bA) s1
  have gt:rdK (semXIR I (.load fDs bA) s1).M fDs=G t:=by
    rw [rdK_congrB (l2.trans (f1 _ (by simp only [bA]; (clear * - hjb; omega)) (by simp only [bK]; (clear * - hjb; omega)))),
      hG t ht]
  generalize semXIR I (.load fDs bA) s1=s2 at l2 f2 hM2 z2 gt
  have g2 : ∀ r,r≠fDs→ r≠bA→ r≠bK→ rd s2.M r=rd s.M r:=fun r a b c =>
    (f2 r a).trans (f1 r b c)
  have hs2:=hM2.1
  have q3:rdK (semXIR I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2).M fPr=1 ∧
      rd (semXIR I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2).M bM =
        toWord 0 ∧
      rd (semXIR I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2).M bN2 =
        toWord k:=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run,rdK]
    refine ⟨?_,?_,?_⟩ <;>
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs2))
      only [rd_set_self,rd_set_ne] <;> rfl
  have f3 : ∀ r,r≠fPr→ r≠bM→ r≠bN2 →
      rd (semXIR I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2).M r =
        rd s2.M r:=fun r a b c => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - a b c; omega)) _
  have hM3:=inv_sem I (P := .blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) (s:=s2)
    (by simp [WF,Prim.dst,fPr,bM,bN2]) hM2
  have z3:=size_sem I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2
  generalize semXIR I (.blk [.const fPr 1,.const bM 0,.const bN2 (toWord k)]) s2=s3
    at q3 f3 hM3 z3
  have g3 : ∀ r,r≠fPr→ r≠bM→ r≠bN2→ r≠fDs→ r≠bA→ r≠bK →
      rd s3.M r=rd s.M r:=fun r a b c d e f => (f3 r a b c).trans (g2 r d e f)
  let Q:ℕ→St→Prop:=fun j st => Inv st.M∧st.M.size=s.M.size ∧
    rdK st.M fPr=(∏ m∈range j,if m=t then 1 else G t + G m)∧rd st.M bM=toWord j ∧
    rd st.M bT=toWord t∧rdK st.M fDs=G t ∧ ∀ y,regs≤y→ rd st.M y=rd s.M y
  have hQ:=loopK_run I (c:=bC2) (n:=bN2) (K:=k) (wInner jb) Q s3 hM3
    (by decide) (by decide) (by decide) q3.2.2 hk ?_ ?_
  rotate_left
  · have ef : ∀ i,i≠bC2→i≠cTmp→ rd (entryK bC2 bN2 (toWord k) s3.M) i=rd s3.M i :=
      fun i a b => entryK_frame _ (Ne.symm a) (Ne.symm b)
    refine ⟨by dsimp only; exact inv_entryK hM3 (by decide),by rw [size_entryK,z3,z2,z1],?_,?_,?_,?_,
      fun y hy => ?_⟩
    · rw [rdK_congrB (ef _ (by decide) (by decide)),q3.1,prod_range_zero]
    · rw [ef _ (by decide) (by decide),q3.2.1]
    · rw [ef _ (by decide) (by decide),g3 _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide),hBt]
    · rw [rdK_congrB ((ef _ (by decide) (by decide)).trans
        (f3 _ (by decide) (by decide) (by decide))),gt]
    · simp only [regs] at hy
      rw [ef _ (by simp only [bC2]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega)),
        g3 _ (by simp only [fPr]; (clear * - hy; omega)) (by simp only [bM]; (clear * - hy; omega)) (by simp only [bN2]; (clear * - hy; omega))
          (by simp only [fDs]; (clear * - hy; omega)) (by simp only [bA]; (clear * - hy; omega)) (by simp only [bK]; (clear * - hy; omega))]
  · rintro j st hj ⟨hM',hz,hP,hm,hb,hd,hH⟩
    obtain ⟨w1,w2,w3,w4,hM''⟩:=wInner_sem I st hM' (jb:=jb) (m:=j) (t:=t) (dt:=G t)
      (by simp only [regs]; omega) (by (clear * - hjb hjb2 hj; omega)) (by (clear * - ht hjb hjb2; omega)) (by (clear * - hjb2 hj; omega)) hm hb hd
    have hrs : ∀ y,regs≤y→ rd (semXIR I (wInner jb) st).M y=rd st.M y :=
      fun y hy => hframe I _ st (lo_wInner jb) y hy
    refine ⟨by (try dsimp only); exact inv_decS hM'' (by decide),by rw [size_decS,size_sem,hz],?_,?_,?_,?_,
      fun y hy => ?_⟩
    · rw [rdK_congrB (rd_decS (by decide) _),w1,hP,prod_range_succ,
        rdK_congrB (hH (jb + j) (by simp only [regs]; (clear * - hjb; omega))),hG j hj]
    · rw [rd_decS (by decide),w2]
    · rw [rd_decS (by decide),w3]
    · rw [rdK_congrB (rd_decS (by decide) _),w4]
    · rw [rd_decS (by simp only [bC2,regs] at hy ⊢; (clear * - hy; omega)),hrs y hy,hH y hy]
  obtain ⟨Q1,Qz,Q2,-,Q4,-,Q6⟩:=hQ
  generalize semXIR I (.loopK bC2 bN2 (toWord k) (wInner jb)) s3=s4 at Q1 Qz Q2 Q4 Q6
  have v5:=invK_sem (I:=I) (s:=s4) Q1 (d:=fIv) (a:=fPr) (by decide) (by decide)
  rw [Q2] at v5
  have hM5:=inv_sem I (wf_invK fIv fPr (by decide)) Q1
  have z5:=size_sem I (invK fIv fPr) s4
  have k5 : ∀ r,12≤r→ r≠fIv→ rd (semXIR I (invK fIv fPr) s4).M r=rd s4.M r :=
    fun r h0 h1 => frK_inv h0 h1
  generalize semXIR I (invK fIv fPr) s4=s5 at v5 hM5 k5 z5
  have t5:rd s5.M bT=toWord t:=(k5 _ (by decide) (by decide)).trans Q4
  obtain ⟨a6,f6,hM6⟩:=addr1_sem I s5 hM5 (d:=bA) (i:=bT) (b:=wb) (by decide)
    (by decide) (by decide) (by decide) t5
  have z6:=size_sem I (.blk (addr1Ps bA bT wb)) s5
  have v6:rdK (semXIR I (.blk (addr1Ps bA bT wb)) s5).M fIv =
      (∏ m∈range k,if m=t then 1 else G t + G m)⁻¹:=by
    rw [rdK_congrB (f6 _ (by decide) (by decide)),v5]
  generalize semXIR I (.blk (addr1Ps bA bT wb)) s5=s6 at a6 f6 hM6 z6 v6
  have hz:wb + t < s6.M.size:=by rw [z6,z5,Qz]; (clear * - ht hsz z1 z2 z3 Qz z5 z6; omega)
  obtain ⟨g1,g2',hM7⟩:=store_sem I s6 hM6 (p:=bA) (v:=fIv) (x:=wb + t) (by decide)
    (by decide) a6 (by simp only [regs]; (clear * - hwb; omega)) (by (clear * - ht hwb2; omega)) hz
  have t7:rd (semXIR I (.store bA fIv) s6).M bT=toWord t:=by
    rw [g2' _ (by simp only [bT]; (clear * - hwb; omega)) (by decide),f6 _ (by decide) (by decide),t5]
  generalize semXIR I (.store bA fIv) s6=s7 at g1 g2' hM7 t7
  obtain ⟨i8,f8,hM8⟩:=bInc_sem I s7 hM7 (r:=bT) (x:=t) (by decide) (by decide) t7
  refine ⟨?_,i8,fun y hy h1' => ?_,hM8⟩
  · rw [rdK_congrB ((f8 (wb + t) (by simp only [bT]; (clear * - hwb; omega))).trans g1),v6]
  · simp only [regs] at hy
    rw [f8 _ (by simp only [bT]; (clear * - hy; omega)),g2' y h1' (by simp only [cTmp]; (clear * - hy; omega)),
      f6 _ (by simp only [bA]; (clear * - hy; omega)) (by simp only [bK]; (clear * - hy; omega)),
      k5 _ (by (clear * - hy; omega)) (by simp only [fIv]; (clear * - hy; omega)),Q6 y (by simp only [regs]; omega)]
theorem wtIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {k jb wb:ℕ} {G:ℕ→BF64}
    (hk:k < 2 ^ 64) (hjb:regs≤jb) (hwb:regs≤wb) (hjb2:jb + k < 2 ^ 64)
    (hwb2:wb + k < 2 ^ 64) (hsz:wb + k≤s.M.size)
    (hdW:jb + k≤wb∨wb + k≤jb) (hG : ∀ m < k,rdK s.M (jb + m)=G m) :
    (∀ t < k,rdK (semXIR I (wtIR k jb wb) s).M (wb + t) =
      (∏ m∈range k,if m=t then 1 else G t + G m)⁻¹) ∧
    (∀ y,regs≤y→(y < wb∨wb + k≤y) →
      rd (semXIR I (wtIR k jb wb) s).M y=rd s.M y) ∧
    Inv (semXIR I (wtIR k jb wb) s).M:=by
  have hs:=hM.1
  rw [wtIR,semXIR_seq]
  have p1:rd (semXIR I (.blk [.const bT 0,.const bN1 (toWord k)]) s).M bT=toWord 0 ∧
      rd (semXIR I (.blk [.const bT 0,.const bN1 (toWord k)]) s).M bN1=toWord k:=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_⟩ <;>
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs))
      only [rd_set_self,rd_set_ne] <;> rfl
  have p3 : ∀ i,i≠bT→i≠bN1 →
      rd (semXIR I (.blk [.const bT 0,.const bN1 (toWord k)]) s).M i=rd s.M i :=
    fun i h1 h2 => by (try rw [sem_blk]); exact rd_runPrims_of_not_writes (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - h1 h2; omega)) _
  have hM1:=inv_sem I (P := .blk [.const bT 0,.const bN1 (toWord k)]) (s:=s)
    (by simp [WF,Prim.dst,bT,bN1]) hM
  have z1:=size_sem I (.blk [.const bT 0,.const bN1 (toWord k)]) s
  generalize semXIR I (.blk [.const bT 0,.const bN1 (toWord k)]) s=s1 at p1 p3 hM1 z1
  let P:ℕ→St→Prop:=fun j st => Inv st.M∧st.M.size=s.M.size∧rd st.M bT=toWord j ∧
    (∀ t < j,rdK st.M (wb + t)=(∏ m∈range k,if m=t then 1 else G t + G m)⁻¹) ∧
    (∀ y,regs≤y→(y < wb∨wb + j≤y)→ rd st.M y=rd s.M y)
  have hfin:=loopK_run I (c:=bC1) (n:=bN1) (K:=k) (wtBody k jb wb) P s1 hM1
    (by decide) (by decide) (by decide) p1.2 hk ?_ ?_
  · exact ⟨hfin.2.2.2.1,fun y hy hy2 => hfin.2.2.2.2 y hy hy2,hfin.1⟩
  · refine ⟨by dsimp only; exact inv_entryK hM1 (by decide),by rw [size_entryK,z1],?_,
      fun t ht => absurd ht (Nat.not_lt_zero _),fun y hy _ => ?_⟩
    · rw [entryK_frame _ (by decide) (by decide),p1.1]
    · simp only [regs] at hy
      rw [entryK_frame _ (by simp only [bC1]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega)),
        p3 _ (by simp only [bT]; (clear * - hy; omega)) (by simp only [bN1]; (clear * - hy; omega))]
  · rintro j st hj ⟨hM',hz,hT',hW,hH⟩
    have hG' : ∀ m < k,rdK st.M (jb + m)=G m:=fun m hm => by
      rw [rdK_congrB (hH (jb + m) (by simp only [regs] at hjb ⊢; (clear * - hjb; omega)) (by (clear * - hdW hj hm; omega))),hG m hm]
    obtain ⟨b1,b2,b3,hM2⟩:=wtBody_sem I st hM' hk hj hjb hwb hjb2 hwb2 (by (clear * - hsz z1 hz; omega)) hG' hT'
    refine ⟨by (try dsimp only); exact inv_decS hM2 (by decide),by rw [size_decS,size_sem,hz],?_,fun t ht => ?_,
      fun y hy hy2 => ?_⟩
    · rw [rd_decS (by decide),b2]
    · rw [rdK_congrB (rd_decS (by simp only [bC1,regs] at hwb ⊢; (clear * - hwb; omega)) _)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [rdK_congrB (b3 _ (by simp only [regs] at hwb ⊢; (clear * - hwb; omega)) (by (clear * - ht; omega))),hW t ht]
      · exact b1
    · rw [rd_decS (by simp only [bC1,regs] at hy ⊢; (clear * - hy; omega)),b3 y hy (by (clear * - hy2; omega)),
        hH y hy (by (clear * - hy2; omega))]
theorem wf_eBody (jb wb eb:ℕ):WF (eBody jb wb eb):=by
  simp [eBody,addr1Ps,WF,Prim.dst,wfK_mul,wfK_inv,bA,bK,fX,fDd,fLp,fIv,fEt,bT,cTmp]
theorem eBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {jb wb eb t:ℕ} {ds lp g w:BF64}
    (hjb:regs≤jb) (hwb:regs≤wb) (heb:regs≤eb) (hjb2:jb + t < 2 ^ 64)
    (hwb2:wb + t < 2 ^ 64) (heb2:eb + t < 2 ^ 64)
    (hsz:eb + t < s.M.size) (hBt:rd s.M bT=toWord t) (hDs:rdK s.M fDs=ds)
    (hLp:rdK s.M fLp=lp) (hG:rdK s.M (jb + t)=g) (hW:rdK s.M (wb + t)=w) :
    rdK (semXIR I (eBody jb wb eb) s).M (eb + t)=w * (ds + g)⁻¹ ∧
    rdK (semXIR I (eBody jb wb eb) s).M fLp=lp * (ds + g) ∧
    rd (semXIR I (eBody jb wb eb) s).M bT=toWord (t + 1) ∧
    rdK (semXIR I (eBody jb wb eb) s).M fDs=ds ∧
    (∀ y,regs≤y→y≠eb + t→ rd (semXIR I (eBody jb wb eb) s).M y=rd s.M y) ∧
    Inv (semXIR I (eBody jb wb eb) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hjb hwb heb
  rw [eBody]
  simp only [semXIR_seq]
  obtain ⟨a1,f1,hM1⟩:=addr1_sem I s hM (d:=bA) (i:=bT) (b:=jb) (by decide) (by decide)
    (by decide) (by decide) hBt
  have z1:=size_sem I (.blk (addr1Ps bA bT jb)) s
  generalize semXIR I (.blk (addr1Ps bA bT jb)) s=s1 at a1 f1 hM1 z1
  obtain ⟨l2,f2,hM2⟩:=load_sem I s1 hM1 (d:=fX) (p:=bA) (x:=jb + t) (by decide)
    (by decide) a1 hjb2
  rw [f1 _ (by simp only [bA]; (clear * - hjb; omega)) (by simp only [bK]; (clear * - hjb; omega))] at l2
  have z2:=size_sem I (.load fX bA) s1
  generalize semXIR I (.load fX bA) s1=s2 at l2 f2 hM2 z2
  have g2 : ∀ r,r≠fX→ r≠bA→ r≠bK→ rd s2.M r=rd s.M r:=fun r a b c =>
    (f2 r a).trans (f1 r b c)
  have hs2:=hM2.1
  have d3:rdK (semXIR I (.blk [.op .xor fDd fDs fX]) s2).M fDd=ds + g:=by
    rw [sem_blk,rdK,rd_xor_run (lt_of_lt_of_le (by decide) hs2),wK_xor,
      g2 fDs (by decide) (by decide) (by decide),l2]
    show rdK s.M fDs + rdK s.M (jb + t)=ds + g
    rw [hDs,hG]
  have f3 : ∀ r,r≠fDd→ rd (semXIR I (.blk [.op .xor fDd fDs fX]) s2).M r=rd s2.M r :=
    fun r h => xorC_frame _ _ _ h _
  have hM3:Inv (semXIR I (.blk [.op .xor fDd fDs fX]) s2).M:=xorC_inv _ _ _ (by decide) hM2
  have z3:=size_sem I (.blk [.op .xor fDd fDs fX]) s2
  generalize semXIR I (.blk [.op .xor fDd fDs fX]) s2=s3 at d3 f3 hM3 z3
  have m4:=mulK_sem (I:=I) (s:=s3) hM3 (d:=fLp) (a:=fLp) (b:=fDd) (by decide)
    (by decide) (by decide) (by decide)
  rw [d3,rdK_congrB ((f3 _ (by decide)).trans (g2 _ (by decide) (by decide) (by decide))),
    hLp] at m4
  have hM4:=inv_sem I (wf_mulK fLp fLp fDd (by decide)) hM3
  have z4:=size_sem I (mulK fLp fLp fDd) s3
  have f4 : ∀ r,9≤r→ r≠fLp→ rd (semXIR I (mulK fLp fLp fDd) s3).M r=rd s3.M r :=
    fun r h0 h1 => frK_mul h0 h1
  have dd4:rdK (semXIR I (mulK fLp fLp fDd) s3).M fDd=ds + g:=by
    rw [rdK_congrB (f4 _ (by decide) (by decide)),d3]
  generalize semXIR I (mulK fLp fLp fDd) s3=s4 at m4 hM4 z4 f4 dd4
  have v5:=invK_sem (I:=I) (s:=s4) hM4 (d:=fIv) (a:=fDd) (by decide) (by decide)
  rw [dd4] at v5
  have hM5:=inv_sem I (wf_invK fIv fDd (by decide)) hM4
  have z5:=size_sem I (invK fIv fDd) s4
  have f5 : ∀ r,12≤r→ r≠fIv→ rd (semXIR I (invK fIv fDd) s4).M r=rd s4.M r :=
    fun r h0 h1 => frK_inv h0 h1
  generalize semXIR I (invK fIv fDd) s4=s5 at v5 hM5 z5 f5
  have K5 : ∀ r,12≤r→ r≠fIv→ r≠fLp→ r≠fDd→ r≠fX→ r≠bA→ r≠bK →
      rd s5.M r=rd s.M r:=fun r h0 a b c d e f =>
    (f5 r h0 a).trans ((f4 r (by (clear * - h0; omega)) b).trans ((f3 r c).trans (g2 r d e f)))
  have Lp5:rdK s5.M fLp=lp * (ds + g):=by
    rw [rdK_congrB (f5 _ (by decide) (by decide)),m4]
  have t5:rd s5.M bT=toWord t:=(K5 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hBt
  have hH5 : ∀ y,256≤y→ rd s5.M y=rd s.M y:=fun y hy =>
    K5 y (by (clear * - hy; omega)) (by simp only [fIv]; (clear * - hy; omega)) (by simp only [fLp]; (clear * - hy; omega))
      (by simp only [fDd]; (clear * - hy; omega)) (by simp only [fX]; (clear * - hy; omega)) (by simp only [bA]; (clear * - hy; omega))
      (by simp only [bK]; (clear * - hy; omega))
  obtain ⟨a6,f6,hM6⟩:=addr1_sem I s5 hM5 (d:=bA) (i:=bT) (b:=wb) (by decide)
    (by decide) (by decide) (by decide) t5
  have z6:=size_sem I (.blk (addr1Ps bA bT wb)) s5
  generalize semXIR I (.blk (addr1Ps bA bT wb)) s5=s6 at a6 f6 hM6 z6
  obtain ⟨l7,f7,hM7⟩:=load_sem I s6 hM6 (d:=fX) (p:=bA) (x:=wb + t) (by decide)
    (by decide) a6 hwb2
  have w7:rdK (semXIR I (.load fX bA) s6).M fX=w:=by
    rw [rdK_congrB (l7.trans ((f6 _ (by simp only [bA]; (clear * - hwb; omega)) (by simp only [bK]; (clear * - hwb; omega))).trans
      (hH5 _ (by (clear * - hjb hwb hjb2; omega))))),hW]
  have z7:=size_sem I (.load fX bA) s6
  generalize semXIR I (.load fX bA) s6=s7 at l7 f7 hM7 z7 w7
  have k7 : ∀ r,r≠fX→ r≠bA→ r≠bK→ rd s7.M r=rd s5.M r:=fun r a b c =>
    (f7 r a).trans (f6 r b c)
  have m8:=mulK_sem (I:=I) (s:=s7) hM7 (d:=fEt) (a:=fX) (b:=fIv) (by decide)
    (by decide) (by decide) (by decide)
  rw [w7,rdK_congrB (k7 _ (by decide) (by decide) (by decide)),v5] at m8
  have hM8:=inv_sem I (wf_mulK fEt fX fIv (by decide)) hM7
  have z8:=size_sem I (mulK fEt fX fIv) s7
  have k8 : ∀ r,9≤r→ r≠fEt→ r≠fX→ r≠bA→ r≠bK →
      rd (semXIR I (mulK fEt fX fIv) s7).M r=rd s5.M r:=fun r h0 a b c d =>
    (frK_mul h0 a).trans (k7 r b c d)
  generalize semXIR I (mulK fEt fX fIv) s7=s8 at m8 hM8 z8 k8
  have t8:rd s8.M bT=toWord t:=(k8 _ (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans t5
  obtain ⟨a9,f9,hM9⟩:=addr1_sem I s8 hM8 (d:=bA) (i:=bT) (b:=eb) (by decide)
    (by decide) (by decide) (by decide) t8
  have z9:=size_sem I (.blk (addr1Ps bA bT eb)) s8
  have E9:rdK (semXIR I (.blk (addr1Ps bA bT eb)) s8).M fEt=w * (ds + g)⁻¹:=by
    rw [rdK_congrB (f9 _ (by decide) (by decide)),m8]
  generalize semXIR I (.blk (addr1Ps bA bT eb)) s8=s9 at a9 f9 hM9 z9 E9
  have hz:eb + t < s9.M.size:=by rw [z9,z8,z7,z6,z5,z4,z3,z2,z1]; exact hsz
  obtain ⟨g1,g2',hM10⟩:=store_sem I s9 hM9 (p:=bA) (v:=fEt) (x:=eb + t) (by decide)
    (by decide) a9 (by simp only [regs]; (clear * - hjb heb hjb2; omega)) heb2 hz
  have K10 : ∀ r,r < 256→ r≠cTmp→ r≠bA→ r≠bK →
      rd (semXIR I (.store bA fEt) s9).M r=rd s8.M r:=fun r hr a b c => by
    rw [g2' r (by (clear * - hjb heb hjb2 hr; omega)) a,f9 r b c]
  generalize semXIR I (.store bA fEt) s9=s10 at g1 g2' hM10 K10
  have t10:rd s10.M bT=toWord t:=(K10 _ (by decide) (by decide) (by decide)
    (by decide)).trans t8
  obtain ⟨i11,f11,hM11⟩:=bInc_sem I s10 hM10 (r:=bT) (x:=t) (by decide) (by decide) t10
  have back : ∀ r,12≤r→ r < 256→ r≠bT→ r≠cTmp→ r≠bA→ r≠bK→ r≠fEt →
      r≠fX→ rd (semXIR I (.blk [.op .add bT bT cOne]) s10).M r=rd s5.M r :=
    fun r h0 hr a b c d e f => (f11 r a).trans ((K10 r hr b c d).trans (k8 r (by (clear * - h0 hr; omega)) e f c d))
  refine ⟨?_,?_,i11,?_,fun y hy h1' => ?_,hM11⟩
  · rw [rdK_congrB ((f11 (eb + t) (by simp only [bT]; (clear * - heb; omega))).trans g1),E9]
  · rw [rdK_congrB (back _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)),Lp5]
  · rw [rdK_congrB ((back _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans (K5 _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))),hDs]
  · simp only [regs] at hy
    rw [f11 _ (by simp only [bT]; (clear * - hy; omega)),g2' y h1' (by simp only [cTmp]; (clear * - hy; omega)),
      f9 _ (by simp only [bA]; (clear * - hy; omega)) (by simp only [bK]; (clear * - hy; omega)),
      k8 _ (by (clear * - hy; omega)) (by simp only [fEt]; (clear * - hy; omega)) (by simp only [fX]; (clear * - hy; omega))
        (by simp only [bA]; (clear * - hy; omega)) (by simp only [bK]; (clear * - hy; omega)),hH5 y hy]
theorem eLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {k jb wb eb:ℕ} {ds:BF64}
    (hk:k < 2 ^ 64) (hjb:regs≤jb) (hwb:regs≤wb) (heb:regs≤eb)
    (hjb2:jb + k < 2 ^ 64) (hwb2:wb + k < 2 ^ 64) (heb2:eb + k < 2 ^ 64)
    (hsz:eb + k≤s.M.size) (hjE:jb + k≤eb∨eb + k≤jb)
    (hwE:wb + k≤eb∨eb + k≤wb)
    (hN:rd s.M bN2=toWord k) (hBt:rd s.M bT=toWord 0) (hDs:rdK s.M fDs=ds)
    (hLp:rdK s.M fLp=1) :
    (∀ t < k,rdK (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) s).M (eb + t) =
      rdK s.M (wb + t) * (ds + rdK s.M (jb + t))⁻¹) ∧
    rdK (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) s).M fLp =
      ∏ t∈range k,(ds + rdK s.M (jb + t)) ∧
    (∀ y,regs≤y→(y < eb∨eb + k≤y) →
      rd (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) s).M y=rd s.M y) ∧
    (∀ r,r < regs→ r≠bC2→ r≠cTmp → ¬ Writes (eBody jb wb eb) r →
      rd (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) s).M r=rd s.M r) ∧
    Inv (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) s).M:=by
  let Q:ℕ→St→Prop:=fun j st => Inv st.M∧st.M.size=s.M.size∧rd st.M bT=toWord j ∧
    rdK st.M fDs=ds∧rdK st.M fLp = ∏ t∈range j,(ds + rdK s.M (jb + t)) ∧
    (∀ t < j,rdK st.M (eb + t)=rdK s.M (wb + t) * (ds + rdK s.M (jb + t))⁻¹) ∧
    (∀ y,regs≤y→(y < eb∨eb + j≤y)→ rd st.M y=rd s.M y) ∧
    (∀ r,r < regs→ r≠bC2→ r≠cTmp → ¬ Writes (eBody jb wb eb) r→ rd st.M r=rd s.M r)
  have ef : ∀ i,i≠bC2→i≠cTmp→ rd (entryK bC2 bN2 (toWord k) s.M) i=rd s.M i :=
    fun i a b => entryK_frame _ (Ne.symm a) (Ne.symm b)
  have h:=loopK_run I (c:=bC2) (n:=bN2) (K:=k) (eBody jb wb eb) Q s hM (by decide)
    (by decide) (by decide) hN hk ⟨by dsimp only; exact inv_entryK hM (by decide),size_entryK ..,by
        rw [ef _ (by decide) (by decide),hBt],
      by rw [rdK_congrB (ef _ (by decide) (by decide)),hDs],
      by rw [rdK_congrB (ef _ (by decide) (by decide)),hLp,prod_range_zero],
      fun t ht => absurd ht (Nat.not_lt_zero _),
      fun y hy _ => ef y (by simp only [regs,bC2] at hy ⊢; (clear * - hy; omega))
        (by simp only [regs,cTmp] at hy ⊢; (clear * - hy; omega)),
      fun r _ h1 h2 _ => ef r h1 h2⟩ ?_
  · exact ⟨h.2.2.2.2.2.1,h.2.2.2.2.1,fun y hy hy2 => h.2.2.2.2.2.2.1 y hy hy2,
      h.2.2.2.2.2.2.2,h.1⟩
  · rintro j st hj ⟨hM',hz,hT',hD,hL,hE,hH,hR⟩
    simp only [regs] at hjb hwb heb
    have hG:rdK st.M (jb + j)=rdK s.M (jb + j) :=
      rdK_congrB (hH _ (by simp only [regs]; (clear * - hjb; omega)) (by (clear * - hjE hwE hj; omega)))
    have hW:rdK st.M (wb + j)=rdK s.M (wb + j) :=
      rdK_congrB (hH _ (by simp only [regs]; (clear * - hwb; omega)) (by (clear * - hwE hj; omega)))
    obtain ⟨b1,b2,b3,b4,b5,hM2⟩:=eBody_sem I st hM' (t:=j) (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by simp only [regs]; omega) (by (clear * - hjb2 hj; omega)) (by (clear * - hwb2 hj; omega)) (by (clear * - heb2 hj; omega))
      (by (clear * - hsz hj hz; omega)) hT' hD hL hG hW
    refine ⟨by (try dsimp only); exact inv_decS hM2 (by decide),by rw [size_decS,size_sem,hz],
      by rw [rd_decS (by decide),b3],
      by rw [rdK_congrB (rd_decS (by decide) _),b4],
      by rw [rdK_congrB (rd_decS (by decide) _),b2,prod_range_succ],fun t ht => ?_,
      fun y hy hy2 => ?_,fun r hr h1 h2 h3 => ?_⟩
    · rw [rdK_congrB (rd_decS (by simp only [bC2]; (clear * - heb; omega)) _)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [rdK_congrB (b5 _ (by simp only [regs]; (clear * - heb; omega)) (by (clear * - ht; omega))),hE t ht]
      · exact b1
    · rw [rd_decS (by simp only [bC2,regs] at hy ⊢; (clear * - hy; omega)),b5 y hy (by (clear * - hy2; omega)),
        hH y hy (by (clear * - hy2; omega))]
    · rw [rd_decS (Ne.symm h1),frame I _ st (wf_eBody jb wb eb) hM' r hr h3,hR r hr h1 h2 h3]
end Lvm.X
end
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXBary.lean@8bff272b (`aBody_sem`, `aLoop_sem`,
-- `cBody_sem`, `cLoop_sem`) for lvm (WP-13b): FR's two-word `F` re-targeted to `K = BF64`; a
-- coordinate's offset is `c` (FR: `2c` in `bCo`), the output cell `ob + k·c + s` (FR: `ob + 2kc + 2s`).
namespace Lvm.X
open RecursionFast Finset
attribute [local irreducible] entryK storeM
theorem lt_mulB {k c j:ℕ} (h:c < j):k * c + k≤k * j:=by
  have:=Nat.mul_le_mul_left k (show c + 1≤j by omega)
  rw [Nat.mul_add,Nat.mul_one] at this; omega
theorem out_ltB {k c C s:ℕ} (hc:c < C) (hs:s < k):k * c + s < k * C:=by
  have:=lt_mulB (k:=k) hc; (clear * - hs this; omega)
theorem cellB_ne {k c c' s s':ℕ} (hs:s < k) (hs':s' < k) (hne:s≠s') :
    k * c + s≠k * c' + s':=by
  intro h
  have h3:c=c':=by
    have:=congrArg (· / k) h
    rwa [Nat.mul_add_div (by (clear * - hs h; omega)),Nat.mul_add_div (by (clear * - hs h; omega)),Nat.div_eq_of_lt hs,
      Nat.div_eq_of_lt hs',add_zero,add_zero] at this
  subst h3; (clear * - hne h; omega)
theorem lo_aBody (jb eb cb cs:ℕ):Lo (aBody jb eb cb cs):=by
  simp [aBody,Lo,addrPs,addr1Ps,Prim.dst,regs,bK,bA,bJ,bT,fY,fX,fAc,bCi,fPr]
  exact lo_mulK (by decide)
theorem wf_aBody (jb eb cb cs:ℕ):WF (aBody jb eb cb cs):=by
  simp [aBody,addrPs,addr1Ps,WF,Prim.dst,wfK_mul,bA,bK,bJ,fY,fX,fPr,fAc,bT,bCi]
theorem aBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {jb eb cb cs t c x:ℕ} {acc:BF64}
    (hjb:regs≤jb) (heb:regs≤eb) (hcb:regs≤cb) (hjb2:jb + t < 2 ^ 64)
    (heb2:eb + t < 2 ^ 64) (hcb2:cb + cs * x + c < 2 ^ 64)
    (hBt:rd s.M bT=toWord t) (hCi:rd s.M bCi=toWord c) (hAc:rdK s.M fAc=acc)
    (hJ:rd s.M (jb + t)=toWord x) :
    rdK (semXIR I (aBody jb eb cb cs) s).M fAc =
      acc + rdK s.M (cb + cs * x + c) * rdK s.M (eb + t) ∧
    rd (semXIR I (aBody jb eb cb cs) s).M bT=toWord (t + 1) ∧
    Inv (semXIR I (aBody jb eb cb cs) s).M:=by
  simp only [regs] at hjb heb hcb
  rw [aBody]
  simp only [semXIR_seq,sem_blk_append]
  obtain ⟨a1,f1,hM1⟩:=addr1_sem I s hM (d:=bA) (i:=bT) (b:=jb) (by decide) (by decide)
    (by decide) (by decide) hBt
  generalize semXIR I (.blk (addr1Ps bA bT jb)) s=s1 at a1 f1 hM1
  obtain ⟨l2,f2,hM2⟩:=load_sem I s1 hM1 (d:=bJ) (p:=bA) (x:=jb + t) (by decide)
    (by decide) a1 hjb2
  rw [f1 _ (by simp only [bA]; (clear * - hjb; omega)) (by simp only [bK]; (clear * - hjb; omega)),hJ] at l2
  generalize semXIR I (.load bJ bA) s1=s2 at l2 f2 hM2
  have k2 : ∀ r,r≠bJ→ r≠bA→ r≠bK→ rd s2.M r=rd s.M r:=fun r a b c =>
    (f2 r a).trans (f1 r b c)
  obtain ⟨c3,f3,hM3⟩:=addr_sem I s2 hM2 (d:=bJ) (i:=bJ) (b:=cb) (m:=cs) (x:=x)
    (by decide) (by decide) (by decide) (by decide) l2
  generalize semXIR I (.blk (addrPs bJ bJ cb cs)) s2=s3 at c3 f3 hM3
  obtain ⟨c4,f4,hM4⟩:=bAdd_sem I s3 hM3 (d:=bJ) (r:=bCi) (x:=cb + cs * x) (y:=c)
    (by decide) (by decide) c3
    ((f3 _ (by decide) (by decide)).trans ((k2 _ (by decide) (by decide) (by decide)).trans hCi))
  generalize semXIR I (.blk [.op .add bJ bJ bCi]) s3=s4 at c4 f4 hM4
  have k4 : ∀ r,r≠bJ→ r≠bA→ r≠bK→ rd s4.M r=rd s.M r:=fun r a b c =>
    (f4 r a).trans ((f3 r a c).trans (k2 r a b c))
  obtain ⟨l5,f5,hM5⟩:=load_sem I s4 hM4 (d:=fY) (p:=bJ) (x:=cb + cs * x + c)
    (by decide) (by decide) c4 hcb2
  have hy:rdK (semXIR I (.load fY bJ) s4).M fY=rdK s.M (cb + cs * x + c) :=
    rdK_congrB (l5.trans (k4 _ (by simp only [bJ]; (clear * - hcb; omega)) (by simp only [bA]; (clear * - hcb; omega))
      (by simp only [bK]; (clear * - hcb; omega))))
  generalize semXIR I (.load fY bJ) s4=s5 at l5 f5 hM5 hy
  have k5 : ∀ r,r≠fY→ r≠bJ→ r≠bA→ r≠bK→ rd s5.M r=rd s.M r:=fun r a b c d =>
    (f5 r a).trans (k4 r b c d)
  obtain ⟨a6,f6,hM6⟩:=addr1_sem I s5 hM5 (d:=bA) (i:=bT) (b:=eb) (by decide)
    (by decide) (by decide) (by decide)
    ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans hBt)
  generalize semXIR I (.blk (addr1Ps bA bT eb)) s5=s6 at a6 f6 hM6
  obtain ⟨l7,f7,hM7⟩:=load_sem I s6 hM6 (d:=fX) (p:=bA) (x:=eb + t) (by decide)
    (by decide) a6 heb2
  have he:rdK (semXIR I (.load fX bA) s6).M fX=rdK s.M (eb + t) :=
    rdK_congrB (l7.trans ((f6 _ (by simp only [bA]; (clear * - heb; omega)) (by simp only [bK]; (clear * - heb; omega))).trans
      (k5 _ (by simp only [fY]; (clear * - heb; omega)) (by simp only [bJ]; (clear * - heb; omega)) (by simp only [bA]; (clear * - heb; omega))
        (by simp only [bK]; (clear * - heb; omega)))))
  generalize semXIR I (.load fX bA) s6=s7 at l7 f7 hM7 he
  have k7 : ∀ r,r≠fX→ r≠bA→ r≠bK→ rd s7.M r=rd s5.M r:=fun r a b c =>
    (f7 r a).trans (f6 r b c)
  have m8:=mulK_sem (I:=I) (s:=s7) hM7 (d:=fPr) (a:=fY) (b:=fX) (by decide)
    (by decide) (by decide) (by decide)
  rw [rdK_congrB (k7 fY (by decide) (by decide) (by decide)),hy,he] at m8
  have hM8:=inv_sem I (wf_mulK fPr fY fX (by decide)) hM7
  have k8 : ∀ r,9≤r→ r≠fPr→ r≠fX→ r≠bA→ r≠bK →
      rd (semXIR I (mulK fPr fY fX) s7).M r=rd s5.M r:=fun r h0 a b c d =>
    (frK_mul h0 a).trans (k7 r b c d)
  generalize semXIR I (mulK fPr fY fX) s7=s8 at m8 hM8 k8
  have hs8:=hM8.1
  have h1:rd s8.M cOne=1:=hM8.2 0 (by decide)
  have ac8:rd s8.M fAc=rd s.M fAc:=(k8 fAc (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (k5 _ (by decide) (by decide) (by decide) (by decide))
  have t8:rd s8.M bT=toWord t:=(k8 bT (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans ((k5 _ (by decide) (by decide) (by decide) (by decide)).trans hBt)
  refine ⟨?_,?_,inv_sem I (P := .blk [.op .xor fAc fAc fPr,.op .add bT bT cOne])
    (by simp [WF,Prim.dst,fAc,bT]) hM8⟩
  · rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rdK]
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs8))
      only [rd_set_self,rd_set_ne]
    rw [eval_xor,wK_xor,ac8]
    show rdK s.M fAc + rdK s8.M fPr=_
    rw [hAc,m8]
  · rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs8))
      only [rd_set_self,rd_set_ne]
    rw [t8,h1,add_one_toWord]
theorem aLoop_sem (I:Array Word) (s:St) (hM:Inv s.M) {k jb eb cb cs c:ℕ} {x:ℕ→ℕ}
    (hk:k < 2 ^ 64) (hjb:regs≤jb) (heb:regs≤eb) (hcb:regs≤cb)
    (hjb2:jb + k < 2 ^ 64) (heb2:eb + k < 2 ^ 64)
    (hcb2 : ∀ t < k,cb + cs * x t + c < 2 ^ 64)
    (hN:rd s.M bN3=toWord k) (hBt:rd s.M bT=toWord 0) (hCi:rd s.M bCi=toWord c)
    (hAc:rdK s.M fAc=0) (hJ : ∀ t < k,rd s.M (jb + t)=toWord (x t)) :
    rdK (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s).M fAc =
      ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t) ∧
    Inv (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s).M ∧
    (∀ y,regs≤y→ rd (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s).M y =
      rd s.M y) ∧
    (∀ r,r < regs→ r≠bC3→ r≠cTmp → ¬ Writes (aBody jb eb cb cs) r →
      rd (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s).M r=rd s.M r):=by
  let Q:ℕ→St→Prop:=fun j st => Inv st.M ∧
    rdK st.M fAc = ∑ t∈range j,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t) ∧
    rd st.M bT=toWord j∧(∀ y,regs≤y→ rd st.M y=rd s.M y) ∧
    (∀ r,r < regs→ r≠bC3→ r≠cTmp → ¬ Writes (aBody jb eb cb cs) r→ rd st.M r=rd s.M r)
  have ef : ∀ i,i≠bC3→i≠cTmp→ rd (entryK bC3 bN3 (toWord k) s.M) i=rd s.M i :=
    fun i a b => entryK_frame _ (Ne.symm a) (Ne.symm b)
  refine (loopK_run I (c:=bC3) (n:=bN3) (K:=k) (aBody jb eb cb cs) Q s hM (by decide)
    (by decide) (by decide) hN hk ⟨by dsimp only; exact inv_entryK hM (by decide),?_,?_,fun y hy => ?_,
      fun r _ h1 h2 _ => ef r h1 h2⟩ ?_) |> fun h => ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.2.2⟩
  · rw [rdK_congrB (ef _ (by decide) (by decide)),hAc,sum_range_zero]
  · rw [ef _ (by decide) (by decide),hBt]
  · simp only [regs] at hy
    exact ef y (by simp only [bC3]; (clear * - hy; omega)) (by simp only [cTmp]; (clear * - hy; omega))
  · rintro j st hj ⟨hM',hA,hT',hH,hR⟩
    have hJ':rd st.M (jb + j)=toWord (x j):=by
      rw [hH _ (by simp only [regs] at hjb ⊢; (clear * - hjb; omega)),hJ j hj]
    have hCi':rd st.M bCi=toWord c:=by
      rw [hR _ (by decide) (by decide) (by decide) (by
        simp [aBody,addrPs,addr1Ps,Writes,Prim.dst,bnw_mulK,bCi,fPr,fAc,bA,bK,bJ,fY,
          fX,bT]),hCi]
    obtain ⟨b1,b2,hM2⟩:=aBody_sem I st hM' (t:=j) (c:=c) (x:=x j) hjb heb hcb (by (clear * - hjb2 hj; omega))
      (by (clear * - heb2 hj; omega)) (hcb2 j hj) hT' hCi' hA hJ'
    have hH2 : ∀ y,regs≤y→ rd (semXIR I (aBody jb eb cb cs) st).M y=rd st.M y :=
      fun y hy => hframe I _ st (lo_aBody jb eb cb cs) y hy
    refine ⟨by (try dsimp only); exact inv_decS hM2 (by decide),?_,by rw [rd_decS (by decide),b2],fun y hy => ?_,
      fun r hr h1 h2 h3 => ?_⟩
    · rw [rdK_congrB (rd_decS (by decide) _),b1,sum_range_succ,
        rdK_congrB (hH (cb + cs * x j + c) (by simp only [regs] at hcb ⊢; (clear * - hcb; omega))),
        rdK_congrB (hH (eb + j) (by simp only [regs] at heb ⊢; (clear * - heb; omega)))]
    · rw [rd_decS (by simp only [bC3,regs] at hy ⊢; (clear * - hy; omega)),hH2 y hy,hH y hy]
    · rw [rd_decS (Ne.symm h1),frame I _ st (wf_aBody jb eb cb cs) hM' r hr h3,
        hR r hr h1 h2 h3]
theorem cBody_sem (I:Array Word) (s:St) (hM:Inv s.M)
    {k jb eb cb cs ob c s0:ℕ} {x:ℕ→ℕ} {lp:BF64}
    (hk:k < 2 ^ 64) (hjb:regs≤jb) (heb:regs≤eb) (hcb:regs≤cb) (hob:regs≤ob)
    (hjb2:jb + k < 2 ^ 64) (heb2:eb + k < 2 ^ 64)
    (hcb2 : ∀ t < k,cb + cs * x t + c < 2 ^ 64) (hcs2:cb + cs * s0 + c < 2 ^ 64)
    (hob2:ob + k * c + s0 < 2 ^ 64) (hsz:ob + k * c + s0 < s.M.size)
    (hCi:rd s.M bCi=toWord c) (hS:rd s.M bS=toWord s0)
    (hLp:rdK s.M fLp=lp) (hZ:rd s.M bZ=bW (decide (lp=0)))
    (hJ : ∀ t < k,rd s.M (jb + t)=toWord (x t)) :
    rdK (semXIR I (cBody k jb eb cb cs ob) s).M (ob + k * c + s0) =
      (if lp=0 then rdK s.M (cb + cs * s0 + c) else
        lp * ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t)) ∧
    rd (semXIR I (cBody k jb eb cb cs ob) s).M bCi=toWord (c + 1) ∧
    (∀ y,regs≤y→y≠ob + k * c + s0 →
      rd (semXIR I (cBody k jb eb cb cs ob) s).M y=rd s.M y) ∧
    Inv (semXIR I (cBody k jb eb cb cs ob) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hjb heb hcb hob
  rw [cBody]
  simp only [semXIR_seq,sem_blk_append]
  have q1:rdK (semXIR I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s).M fAc=0 ∧
      rd (semXIR I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s).M bT =
        toWord 0 ∧
      rd (semXIR I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s).M bN3 =
        toWord k:=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run,rdK]
    refine ⟨?_,?_,?_⟩ <;>
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs))
      only [rd_set_self,rd_set_ne] <;> rfl
  have f1 : ∀ i,i≠fAc→i≠bT→i≠bN3 →
      rd (semXIR I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s).M i=rd s.M i :=
    fun i a b c => by rw [sem_blk]; exact rd_runPrims_of_not_writes (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false]
      rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst] <;> (clear * - a b c; omega)) _
  have hM1:=inv_sem I (P := .blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) (s:=s)
    (by simp [WF,Prim.dst,fAc,bT,bN3]) hM
  have z1:=size_sem I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s
  generalize semXIR I (.blk [.const fAc 0,.const bT 0,.const bN3 (toWord k)]) s=s1
    at q1 f1 hM1 z1
  have hH1 : ∀ y,256≤y→ rd s1.M y=rd s.M y:=fun y hy =>
    f1 y (by simp only [fAc]; (clear * - hy; omega)) (by simp only [bT]; (clear * - hy; omega)) (by simp only [bN3]; (clear * - hy; omega))
  obtain ⟨A1,hM2,A3,A4⟩:=aLoop_sem I s1 hM1 (k:=k) (jb:=jb) (eb:=eb) (cb:=cb)
    (cs:=cs) (c:=c) (x:=x) hk (by simp only [regs]; omega) (by simp only [regs]; omega)
    (by simp only [regs]; omega) hjb2 heb2 hcb2 q1.2.2 q1.2.1
    ((f1 _ (by decide) (by decide) (by decide)).trans hCi) q1.1
    (fun t ht => by rw [hH1 _ (by (clear * - hjb; omega)),hJ t ht])
  have nw : ∀ r,r∈[bZ,bS,bCi,fLp] → ¬ Writes (aBody jb eb cb cs) r:=by
    simp [aBody,addrPs,addr1Ps,Writes,Prim.dst,bnw_mulK,bZ,bS,bCi,fLp,fPr,fAc,bA,bK,
      bJ,fY,fX,bT]
  have R2 : ∀ r,r∈[bZ,bS,bCi,fLp] →
      rd (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s1).M r=rd s.M r :=
    fun r hr => by
      have:r < regs∧r≠bC3∧r≠cTmp∧r≠fAc∧r≠bT∧r≠bN3:=by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide
      obtain ⟨a,b,c',d,e,f⟩:=this
      rw [A4 r a b c' (nw r hr),f1 r d e f]
  replace A1:rdK (semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s1).M fAc =
      ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t):=by
    rw [A1]
    exact Finset.sum_congr rfl fun t _ => by
      rw [rdK_congrB (hH1 (cb + cs * x t + c) (by (clear * - hcb hcs2; omega))),rdK_congrB (hH1 (eb + t) (by (clear * - heb; omega)))]
  have z2:=size_sem I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s1
  generalize semXIR I (.loopK bC3 bN3 (toWord k) (aBody jb eb cb cs)) s1=s2
    at A1 hM2 A3 A4 R2 z2
  have H2 : ∀ y,regs≤y→ rd s2.M y=rd s.M y:=fun y hy =>
    (A3 y hy).trans (hH1 y (by simp only [regs] at hy; omega))
  have st3:rdK (semXIR I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2).M fAc =
        (if lp=0 then rdK s.M (cb + cs * s0 + c) else
          lp * ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t)) ∧
      (∀ r,r∈[bS,bCi] →
        rd (semXIR I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2).M r=rd s.M r) ∧
      (∀ y,regs≤y→ rd (semXIR I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2).M y =
        rd s.M y) ∧
      Inv (semXIR I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2).M:=by
    have wy:WF (yIR cb cs):=by simp [yIR,addrPs,WF,Prim.dst,bA,bK,fAc]
    have ly:Lo (yIR cb cs):=by simp [yIR,addrPs,Lo,Prim.dst,bA,bK,fAc,regs]
    have nwy : ∀ r,r∈[bS,bCi] → ¬ Writes (yIR cb cs) r:=by
      simp [yIR,addrPs,Writes,Prim.dst,bA,bK,fAc,bS,bCi]
    have nwm : ∀ r,r∈[bS,bCi] → ¬ Writes (mulK fAc fLp fAc) r:=by
      simp [bnw_mulK,fAc,bS,bCi]
    have mem3 : ∀ r,r∈[bS,bCi]→ r < regs∧r∈[bZ,bS,bCi,fLp]:=by
      simp [bS,bCi,regs]
    rw [semXIR_ite,R2 bZ (by simp),hZ]
    by_cases hl:lp=0
    · rw [decide_eq_true hl,if_neg bW_ne_zero,if_pos hl]
      refine ⟨?_,fun r hr => ?_,fun y hy => (hframe I _ s2 ly y hy).trans (H2 y hy),
        inv_sem I wy hM2⟩
      · rw [yIR,semXIR_seq,sem_blk_append]
        obtain ⟨c1,f1',hMa⟩:=addr_sem I s2 hM2 (d:=bA) (i:=bS) (b:=cb) (m:=cs)
          (x:=s0) (by decide) (by decide) (by decide) (by decide) ((R2 bS (by simp)).trans hS)
        obtain ⟨c2,f2',hMb⟩:=bAdd_sem I _ hMa (d:=bA) (r:=bCi) (x:=cb + cs * s0)
          (y:=c) (by decide) (by decide) c1
          ((f1' _ (by decide) (by decide)).trans ((R2 bCi (by simp)).trans hCi))
        obtain ⟨l1,-,-⟩:=load_sem I _ hMb (d:=fAc) (p:=bA) (x:=cb + cs * s0 + c)
          (by decide) (by decide) c2 hcs2
        rw [rdK_congrB (l1.trans ((f2' _ (by simp only [bA]; (clear * - hcb; omega))).trans
          ((f1' _ (by simp only [bA]; (clear * - hcb; omega)) (by simp only [bK]; (clear * - hcb; omega))).trans
            (H2 _ (by simp only [regs]; (clear * - hcb; omega))))))]
      · rw [frame I _ s2 wy hM2 r (mem3 r hr).1 (nwy r hr),R2 r (mem3 r hr).2]
    · rw [decide_eq_false hl,bW_false,if_pos rfl,if_neg hl]
      refine ⟨?_,fun r hr => ?_,fun y hy => (hframe I _ s2 (lo_mulK (by decide)) y hy).trans
        (H2 y hy),inv_sem I (wf_mulK _ _ _ (by decide)) hM2⟩
      · rw [mulK_sem hM2 (by decide) (by decide) (by decide) (by decide),A1,
          rdK_congrB (R2 fLp (by simp)),hLp]
      · rw [frame I _ s2 (wf_mulK _ _ _ (by decide)) hM2 r (mem3 r hr).1 (nwm r hr),
          R2 r (mem3 r hr).2]
  obtain ⟨v3,r3,h3,hM3⟩:=st3
  have z3:=size_sem I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2
  generalize semXIR I (.ite bZ (yIR cb cs) (mulK fAc fLp fAc)) s2=s3 at v3 r3 h3 hM3 z3
  obtain ⟨o1,g1,hM4⟩:=addr_sem I s3 hM3 (d:=bA) (i:=bCi) (b:=ob) (m:=k) (x:=c)
    (by decide) (by decide) (by decide) (by decide) ((r3 bCi (by simp)).trans hCi)
  have z4:=size_sem I (.blk (addrPs bA bCi ob k)) s3
  generalize semXIR I (.blk (addrPs bA bCi ob k)) s3=s4 at o1 g1 hM4 z4
  obtain ⟨o2,g2,hM5⟩:=bAdd_sem I s4 hM4 (d:=bA) (r:=bS) (x:=ob + k * c) (y:=s0)
    (by decide) (by decide) o1 ((g1 _ (by decide) (by decide)).trans ((r3 bS (by simp)).trans hS))
  have z5:=size_sem I (.blk [.op .add bA bA bS]) s4
  generalize semXIR I (.blk [.op .add bA bA bS]) s4=s5 at o2 g2 hM5 z5
  have hz:ob + k * c + s0 < s5.M.size:=by rw [z5,z4,z3,z2,z1]; exact hsz
  obtain ⟨w1,w2,hM6⟩:=store_sem I s5 hM5 (p:=bA) (v:=fAc) (x:=ob + k * c + s0)
    (by decide) (by decide) o2 (by simp only [regs]; (clear * - hob; omega)) hob2 hz
  have K6 : ∀ r,r < 256→ r≠cTmp→ r≠bA→ r≠bK →
      rd (semXIR I (.store bA fAc) s5).M r=rd s3.M r:=fun r hr a b c' => by
    rw [w2 r (by (clear * - hob hr; omega)) a,g2 r b,g1 r b c']
  generalize semXIR I (.store bA fAc) s5=s6 at w1 w2 hM6 K6
  obtain ⟨i7,f7,hM7⟩:=bInc_sem I s6 hM6 (r:=bCi) (x:=c) (by decide) (by decide)
    ((K6 _ (by decide) (by decide) (by decide) (by decide)).trans ((r3 bCi (by simp)).trans hCi))
  refine ⟨?_,i7,fun y hy hy1 => ?_,hM7⟩
  · rw [rdK_congrB ((f7 (ob + k * c + s0) (by simp only [bCi]; (clear * - hob; omega))).trans w1),
      rdK_congrB ((g2 fAc (by decide)).trans (g1 fAc (by decide) (by decide))),v3]
  · simp only [regs] at hy
    rw [f7 _ (by simp only [bCi]; (clear * - hy; omega)),w2 y hy1 (by simp only [cTmp]; (clear * - hy; omega)),
      g2 _ (by simp only [bA]; (clear * - hy; omega)),g1 _ (by simp only [bA]; (clear * - hy; omega)) (by simp only [bK]; (clear * - hy; omega)),
      h3 y (by simp only [regs]; omega)]
theorem wf_cBody (k jb eb cb cs ob:ℕ):WF (cBody k jb eb cb cs ob):=by
  simp [cBody,aBody,yIR,addrPs,addr1Ps,WF,Writes,Prim.dst,wfK_mul,bnw_mulK,bA,bK,bJ,
    fY,fX,fPr,fAc,fLp,bT,bN3,bC3,bCi,bS,cTmp,regs]
theorem cLoop_sem (I:Array Word) (s:St) (hM:Inv s.M)
    {k C jb eb cb cs ob s0:ℕ} {x:ℕ→ℕ} {lp:BF64}
    (hk:k < 2 ^ 64) (hC:C < 2 ^ 64) (hjb:regs≤jb) (heb:regs≤eb) (hcb:regs≤cb)
    (hob:regs≤ob) (hjb2:jb + k < 2 ^ 64) (heb2:eb + k < 2 ^ 64)
    (hcb2 : ∀ t < k,∀ c < C,cb + cs * x t + c < 2 ^ 64)
    (hcs2 : ∀ c < C,cb + cs * s0 + c < 2 ^ 64) (hs0:s0 < k)
    (hob2:ob + k * C < 2 ^ 64) (hsz:ob + k * C≤s.M.size)
    (hOJ:ob + k * C≤jb∨jb + k≤ob) (hOE:ob + k * C≤eb∨eb + k≤ob)
    (hOY : ∀ c < C,∀ j,j∈(List.range k).map x∨j=s0 →
      ob + k * C≤cb + cs * j + c∨cb + cs * j + c < ob)
    (hN:rd s.M bN2=toWord C) (hCi:rd s.M bCi=toWord 0)
    (hS:rd s.M bS=toWord s0) (hLp:rdK s.M fLp=lp) (hZ:rd s.M bZ=bW (decide (lp=0)))
    (hJ : ∀ t < k,rd s.M (jb + t)=toWord (x t)) :
    (∀ c < C,rdK (semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) s).M
        (ob + k * c + s0) =
      (if lp=0 then rdK s.M (cb + cs * s0 + c) else
        lp * ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t))) ∧
    (∀ y,regs≤y→(∀ c < C,y≠ob + k * c + s0) →
      rd (semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) s).M y=rd s.M y) ∧
    (∀ r,r < regs→ r≠bC2→ r≠cTmp → ¬ Writes (cBody k jb eb cb cs ob) r →
      rd (semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) s).M r=rd s.M r) ∧
    Inv (semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) s).M:=by
  simp only [regs] at hjb heb hcb hob
  let V:ℕ→BF64:=fun c => if lp=0 then rdK s.M (cb + cs * s0 + c) else
    lp * ∑ t∈range k,rdK s.M (cb + cs * x t + c) * rdK s.M (eb + t)
  let Q:ℕ→St→Prop:=fun j st => Inv st.M∧st.M.size=s.M.size∧rd st.M bCi=toWord j ∧
    (∀ c < j,rdK st.M (ob + k * c + s0)=V c) ∧
    (∀ y,regs≤y→(∀ c < j,y≠ob + k * c + s0)→ rd st.M y=rd s.M y) ∧
    (∀ r,r < regs→ r≠bC2→ r≠cTmp → ¬ Writes (cBody k jb eb cb cs ob) r→ rd st.M r=rd s.M r)
  have ef : ∀ i,i≠bC2→i≠cTmp→ rd (entryK bC2 bN2 (toWord C) s.M) i=rd s.M i :=
    fun i a b => entryK_frame _ (Ne.symm a) (Ne.symm b)
  have h:=loopK_run I (c:=bC2) (n:=bN2) (K:=C) (cBody k jb eb cb cs ob) Q s hM (by decide)
    (by decide) (by decide) hN hC ⟨by dsimp only; exact inv_entryK hM (by decide),size_entryK ..,by
        rw [ef _ (by decide) (by decide),hCi],
      fun c hc => absurd hc (Nat.not_lt_zero _),
      fun y hy _ => ef y (by simp only [regs,bC2] at hy ⊢; (clear * - hy; omega))
        (by simp only [regs,cTmp] at hy ⊢; (clear * - hy; omega)),
      fun r _ h1 h2 _ => ef r h1 h2⟩ ?_
  · exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.1⟩
  · rintro j st hj ⟨hM',hz,hCi',hV,hH,hR⟩
    have nwc : ∀ r,r∈[bS,fLp,bZ] → ¬ Writes (cBody k jb eb cb cs ob) r:=by
      simp [cBody,aBody,yIR,addrPs,addr1Ps,Writes,Prim.dst,bnw_mulK,bA,bK,bJ,fY,fX,
        fPr,fAc,bT,bN3,bC3,bCi,cTmp,bS,fLp,bZ]
    have R : ∀ r,r∈[bS,fLp,bZ]→ rd st.M r=rd s.M r:=fun r hr => by
      have:r < regs∧r≠bC2∧r≠cTmp:=by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide
      exact hR r this.1 this.2.1 this.2.2 (nwc r hr)
    have hHy : ∀ y,regs≤y→(y < ob∨ob + k * C≤y)→ rd st.M y=rd s.M y :=
      fun y hy hy2 => hH y hy fun c hc => by
        have:=out_ltB (k:=k) (show c < C by (clear * - hj hc; omega)) hs0
        (clear * - hy2 this; omega)
    have hk2:=out_ltB (k:=k) hj hs0
    obtain ⟨b1,b2,b3,hM2⟩:=cBody_sem I st hM' (c:=j) (s0:=s0) (x:=x) (lp:=lp) hk
      (by simp only [regs]; omega) (by simp only [regs]; omega) (by simp only [regs]; omega)
      (by simp only [regs]; omega) hjb2 heb2 (fun t ht => hcb2 t ht j hj) (hcs2 j hj) (by (clear * - hob2 hk2; omega))
      (by rw [hz]; (clear * - hsz hz hk2; omega)) hCi' ((R bS (by simp)).trans hS)
      (by rw [rdK_congrB (R fLp (by simp)),hLp]) ((R bZ (by simp)).trans hZ)
      (fun t ht => by
        rw [hHy _ (by simp only [regs]; (clear * - hjb; omega)) (by rcases hOJ with h | h <;> (clear * - h ht; omega)),hJ t ht])
    refine ⟨by (try dsimp only); exact inv_decS hM2 (by decide),by rw [size_decS,size_sem,hz],
      by rw [rd_decS (by decide),b2],fun c hc => ?_,
      fun y hy hy2 => ?_,fun r hr h1 h2 h3 => ?_⟩
    · rw [rdK_congrB (rd_decS (by simp only [bC2]; (clear * - hob hob2; omega)) _)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
      · have hlt:=lt_mulB (k:=k) hc
        rw [rdK_congrB (b3 _ (by simp only [regs]; (clear * - hob; omega)) (by (clear * - hs0 hlt; omega))),hV c hc]
      · rw [b1]
        have hy' : ∀ j',j'∈(List.range k).map x∨j'=s0 →
            rdK st.M (cb + cs * j' + c)=rdK s.M (cb + cs * j' + c):=fun j' hj' =>
          rdK_congrB (hHy _ (by simp only [regs]; (clear * - hC hcb hj; omega))
            (by rcases hOY c hj j' hj' with h | h <;> (clear * - h; omega)))
        simp only [V]
        split_ifs
        · exact hy' s0 (.inr rfl)
        · refine congrArg (lp * ·) (Finset.sum_congr rfl fun t ht => ?_)
          have ht':=Finset.mem_range.1 ht
          rw [hy' (x t) (.inl (List.mem_map.2 ⟨t,List.mem_range.2 ht',rfl⟩)),
            rdK_congrB (hHy _ (by simp only [regs]; (clear * - heb; omega)) (by rcases hOE with h | h <;> (clear * - h ht'; omega)))]
    · rw [rd_decS (by simp only [bC2,regs] at hy ⊢; (clear * - hy; omega)),b3 y hy (hy2 j (by (clear * -; omega))),
        hH y hy fun c hc => hy2 c (by (clear * - hc; omega))]
    · rw [rd_decS (Ne.symm h1),frame I _ st (wf_cBody k jb eb cb cs ob) hM' r hr h3,
        hR r hr h1 h2 h3]
end Lvm.X
end
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
attribute [local irreducible] entryK storeM runPrims
theorem sBody_sem (I:Array Word) (s:St) (hM:Inv s.M)
    {k C jb wb eb cb cs ob s0:ℕ} {x:ℕ→ℕ}
    (hk:k < 2 ^ 64) (hC:C < 2 ^ 64) (hs0:s0 < k)
    (hjb:regs≤jb) (hwb:regs≤wb) (heb:regs≤eb) (hcb:regs≤cb) (hob:regs≤ob)
    (hjb2:jb + k < 2 ^ 64) (hwb2:wb + k < 2 ^ 64) (heb2:eb + k < 2 ^ 64)
    (hcb2 : ∀ t < k,∀ c < C,cb + cs * x t + c < 2 ^ 64)
    (hcs2 : ∀ c < C,cb + cs * s0 + c < 2 ^ 64)
    (hob2:ob + k * C < 2 ^ 64) (hsz:ob + k * C≤s.M.size) (hszE:eb + k≤s.M.size)
    (hjE:jb + k≤eb∨eb + k≤jb) (hwE:wb + k≤eb∨eb + k≤wb)
    (hOJ:ob + k * C≤jb∨jb + k≤ob) (hOE:ob + k * C≤eb∨eb + k≤ob)
    (hOY : ∀ c < C,∀ j,j∈(List.range k).map x∨j=s0 →
      (ob + k * C≤cb + cs * j + c∨cb + cs * j + c < ob) ∧
      (eb + k≤cb + cs * j + c∨cb + cs * j + c < eb))
    (hS:rd s.M bS=toWord s0) (hJ : ∀ t < k,rd s.M (jb + t)=toWord (x t)) :
    (∀ c < C,rdK (semXIR I (sBody k C jb wb eb cb cs ob) s).M (ob + k * c + s0) =
      (if ∏ t∈range k,(ptK s0 + rdK s.M (jb + t))=0 then rdK s.M (cb + cs * s0 + c)
       else (∏ t∈range k,(ptK s0 + rdK s.M (jb + t))) *
        ∑ t∈range k,rdK s.M (cb + cs * x t + c) *
          (rdK s.M (wb + t) * (ptK s0 + rdK s.M (jb + t))⁻¹))) ∧
    rd (semXIR I (sBody k C jb wb eb cb cs ob) s).M bS=toWord (s0 + 1) ∧
    (∀ y,regs≤y→(y < eb∨eb + k≤y)→(∀ c < C,y≠ob + k * c + s0) →
      rd (semXIR I (sBody k C jb wb eb cb cs ob) s).M y=rd s.M y) ∧
    Inv (semXIR I (sBody k C jb wb eb cb cs ob) s).M:=by
  have hs:=hM.1
  rw [sBody]
  simp only [semXIR_seq]
  have r0:rd (semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
        .const bN2 (toWord k)]) s).M fDs=toWord s0 ∧
      rdK (semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
        .const bN2 (toWord k)]) s).M fLp=1 ∧
      rd (semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
        .const bN2 (toWord k)]) s).M bT=toWord 0 ∧
      rd (semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
        .const bN2 (toWord k)]) s).M bN2=toWord k ∧
      rd (semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
        .const bN2 (toWord k)]) s).M bS=toWord s0:=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run,rdK]
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs))
      only [rd_set_self,rd_set_ne,hS,or_self_eval] <;> rfl
  have H0:=hframe I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
    .const bN2 (toWord k)]) s (by simp [Lo,Prim.dst,regs,fDs,fLp,bT,bN2])
  have hM0:=inv_sem I (P := .blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
    .const bN2 (toWord k)]) (s:=s) (by simp [WF,Prim.dst,fDs,fLp,bT,bN2]) hM
  have z0:=size_sem I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
    .const bN2 (toWord k)]) s
  generalize semXIR I (.blk [.op .or fDs bS bS,.const fLp 1,.const bT 0,
    .const bN2 (toWord k)]) s=q0 at r0 H0 hM0 z0
  obtain ⟨e1,e2,e3,e4,hM1⟩:=eLoop_sem I q0 hM0 (k:=k) (jb:=jb) (wb:=wb) (eb:=eb)
    (ds:=ptK s0) hk hjb hwb heb hjb2 hwb2 heb2 (by rw [z0]; exact hszE) hjE hwE r0.2.2.2.1
    r0.2.2.1 (rdK_toWord r0.1) r0.2.1
  have nw_e : ¬ Writes (eBody jb wb eb) bS:=by
    simp [eBody,addr1Ps,Writes,Prim.dst,bnw_mulK,bnw_invK,bA,bK,fX,fDd,fLp,fIv,fEt,
      bT,bS,cTmp]
  have r1:rd (semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) q0).M bS=toWord s0 :=
    (e4 bS (by decide) (by decide) (by decide) nw_e).trans r0.2.2.2.2
  have z1:=size_sem I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) q0
  generalize semXIR I (.loopK bC2 bN2 (toWord k) (eBody jb wb eb)) q0=q1 at e1 e2 e3 e4 hM1 z1 r1
  have hjt : ∀ t < k,rdK q0.M (jb + t)=rdK s.M (jb + t):=fun t _ =>
    rdK_congrB (H0 (jb + t) (by simp only [regs] at hjb ⊢; (clear * - hjb; omega)))
  have hL1:rdK q1.M fLp = ∏ t∈range k,(ptK s0 + rdK s.M (jb + t)):=by
    rw [e2]
    exact Finset.prod_congr rfl fun t ht => by rw [hjt t (Finset.mem_range.1 ht)]
  have hs1:=hM1.1
  have r2:rd (semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
        .const bN2 (toWord C)]) q1).M bN2=toWord C ∧
      rd (semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
        .const bN2 (toWord C)]) q1).M bCi=toWord 0 ∧
      rd (semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
        .const bN2 (toWord C)]) q1).M bS=toWord s0 ∧
      rd (semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
        .const bN2 (toWord C)]) q1).M fLp=rd q1.M fLp:=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,?_⟩ <;>
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs1))
      only [rd_set_self,rd_set_ne,r1] <;> rfl
  have r2z:rd (semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
      .const bN2 (toWord C)]) q1).M bZ=bW (decide (rdK q1.M fLp=0)):=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide |
      ((try simp only [size_set]); exact lt_of_lt_of_le (by decide) hs1))
      only [rd_set_self,rd_set_ne]
    rw [eq_bW]
    congr 1
    exact decide_eq_decide.mpr (wK_eq_zero _).symm
  have H2:=hframe I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
    .const bN2 (toWord C)]) q1 (by simp [Lo,Prim.dst,regs,bK,bZ,bCi,bN2])
  have hM2:=inv_sem I (P := .blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
    .const bN2 (toWord C)]) (s:=q1) (by simp [WF,Prim.dst,bK,bZ,bCi,bN2]) hM1
  have z2:=size_sem I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
    .const bN2 (toWord C)]) q1
  generalize semXIR I (.blk [.const bK 0,.op .eq bZ fLp bK,.const bCi 0,
    .const bN2 (toWord C)]) q1=q2 at r2 r2z H2 hM2 z2
  have Hq2 : ∀ y,regs≤y→(y < eb∨eb + k≤y)→ rd q2.M y=rd s.M y:=fun y hy hy2 =>
    (H2 y hy).trans ((e3 y hy hy2).trans (H0 y hy))
  have hE2 : ∀ t < k,rdK q2.M (eb + t) =
      rdK s.M (wb + t) * (ptK s0 + rdK s.M (jb + t))⁻¹:=fun t ht => by
    rw [rdK_congrB (H2 (eb + t) (by simp only [regs] at heb ⊢; (clear * - heb; omega))),e1 t ht,
      rdK_congrB (H0 (wb + t) (by simp only [regs] at hwb ⊢; (clear * - hwb; omega))),hjt t ht]
  obtain ⟨c1,c2,c3,hM3⟩:=cLoop_sem I q2 hM2 (k:=k) (C:=C) (jb:=jb) (eb:=eb) (cb:=cb)
    (cs:=cs) (ob:=ob) (s0:=s0) (x:=x) (lp:=rdK q1.M fLp) hk hC hjb heb hcb hob hjb2
    heb2 hcb2 hcs2 hs0 hob2 (by rw [z2,z1,z0]; exact hsz) hOJ hOE
    (fun c hc j hj => (hOY c hc j hj).1) r2.1 r2.2.1 r2.2.2.1 (rdK_congrB r2.2.2.2) r2z
    (fun t ht => by
      rw [Hq2 _ (by simp only [regs] at hjb ⊢; (clear * - hjb; omega)) (by rcases hjE with h | h <;> (clear * - ht h; omega)),
        hJ t ht])
  have nw_c : ¬ Writes (cBody k jb eb cb cs ob) bS:=by
    simp [cBody,aBody,yIR,addrPs,addr1Ps,Writes,Prim.dst,bnw_mulK,bA,bK,bJ,fY,fX,fPr,
      fAc,bT,bN3,bC3,bCi,cTmp,bS]
  have r3:rd (semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) q2).M bS =
      toWord s0 :=
    (c3 bS (by decide) (by decide) (by decide) nw_c).trans r2.2.2.1
  generalize semXIR I (.loopK bC2 bN2 (toWord C) (cBody k jb eb cb cs ob)) q2=q3
    at c1 c2 c3 hM3 r3
  obtain ⟨i1,i2,hM4⟩:=bInc_sem I q3 hM3 (r:=bS) (x:=s0) (by decide) (by decide) r3
  refine ⟨fun c hc => ?_,i1,fun y hy hy2 hy3 => ?_,hM4⟩
  · rw [rdK_congrB (i2 (ob + k * c + s0) (by simp only [regs] at hob; simp only [bS]; (clear * - hob; omega))),
      c1 c hc,hL1]
    have hy' : ∀ j,j∈(List.range k).map x∨j=s0 →
        rdK q2.M (cb + cs * j + c)=rdK s.M (cb + cs * j + c):=fun j hj =>
      rdK_congrB (Hq2 _ (by simp only [regs] at hcb ⊢; (clear * - hC hcb hc; omega))
        (by rcases (hOY c hc j hj).2 with h | h <;> (clear * - h; omega)))
    split_ifs
    · exact hy' s0 (.inr rfl)
    · refine congrArg (_ * ·) (Finset.sum_congr rfl fun t ht => ?_)
      have ht':=Finset.mem_range.1 ht
      rw [hy' (x t) (.inl (List.mem_map.2 ⟨t,List.mem_range.2 ht',rfl⟩)),hE2 t ht']
  · rw [i2 y (by simp only [regs] at hy; simp only [bS]; (clear * - hy; omega)),c2 y hy hy3,Hq2 y hy hy2]
end Lvm.X
end

-- LvmXEqT.lean
section
-- WP-13b: the `eq` table of the fold challenges on the machine (BLUEPRINT §6.2 step 5, the fold's weights).
-- adapted from rf-k/submissions/flock-recursive/lean/FRXEqT.lean@8bff272b (`omPs`, `bitPs`, `eqBody`, `entPre`,
-- `entAd`, `eqEnt`, `eqtIR`, `bit_word`, `rdK_one_sub` and their `*_sem`, `wf_eqtIR`, `noLoopT_eqtIR`,
-- `outs_eqtIR`, `cost_eqtIR`, `eqBits_ctl`; renamed `eqt*`/`et*`): FR's 4-word `K` becomes lvm's 3-word
-- `E = Ext3`, FR's challenges at stride 8 in the chain's answers (`sAt_words`, dropped) a plain table at
-- stride 3, FR's 2-word `ldF`/`stF` the 3-word `eqtLdE`/`eqtStE` (new).


namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
attribute [local irreducible] entryK storeM
                                         def etA:ℕ:=25
                                             def etS:ℕ:=28
                                   def etO:ℕ:=31
                      def etX:ℕ:=206
                       def etV:ℕ:=207
                   def etAd:ℕ:=208
                       def etBit:ℕ:=209
                         def etK:ℕ:=210
                                  def etC1:ℕ:=211
                  def etN1:ℕ:=212
                                   def etC2:ℕ:=213
                  def etN2:ℕ:=214
/-- `etO := 1 + etS` (`1 − α` in characteristic 2): coordinate 0 xor `1`, the others copied. -/
def eqtOm:List Prim :=
  [.op .xor etO etS cOne,.op .or (etO + 1) (etS + 1) (etS + 1),.op .or (etO + 2) (etS + 2) (etS + 2)]
def eqtBitPs:List Prim :=
  [.op .shr etBit etX etV,.op .and etBit etBit cOne,.op .add etV etV cOne]
def eqtLd1 (d p:ℕ):XIR := .seq (.load d p) (.blk [.op .add p p cOne])
def eqtLdE (d p:ℕ):XIR := .seq (eqtLd1 d p) (.seq (eqtLd1 (d + 1) p) (eqtLd1 (d + 2) p))
def eqtSt1 (p v:ℕ):XIR := .seq (.store p v) (.blk [.op .add p p cOne])
def eqtStE (p v:ℕ):XIR := .seq (eqtSt1 p v) (.seq (eqtSt1 p (v + 1)) (eqtSt1 p (v + 2)))
def eqtBody:XIR :=
  .seq (eqtLdE etS etAd) (.seq (.blk eqtOm) (.seq (.blk eqtBitPs)
    (.ite etBit (mulE etA etA etS) (mulE etA etA etO))))
def eqtPre (ℓ aB:ℕ):List Prim :=
  [.const etA 1,.const (etA + 1) 0,.const (etA + 2) 0,.const etV 0,.const etAd (toWord aB),
   .const etN2 (toWord ℓ)]
def eqtAd (qB:ℕ):List Prim :=
  [.op .add etAd etX etX,.op .add etAd etAd etX,.const etK (toWord qB),.op .add etAd etAd etK]
def eqtEnt (ℓ aB qB:ℕ):XIR :=
  .seq (.blk (eqtPre ℓ aB)) (.seq (.loopK etC2 etN2 (toWord ℓ) eqtBody) (.seq (.blk (eqtAd qB))
    (.seq (eqtStE etAd etA) (.blk [.op .add etX etX cOne]))))
def eqtIR (ℓ aB qB:ℕ):XIR :=
  .seq (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))])
    (.loopK etC1 etN1 (toWord (2 ^ ℓ)) (eqtEnt ℓ aB qB))
theorem wf_eqtIR (ℓ aB qB:ℕ):WF (eqtIR ℓ aB qB):=by
  simp +decide [eqtIR,eqtEnt,eqtBody,eqtLdE,eqtLd1,eqtStE,eqtSt1,eqtOm,eqtBitPs,eqtPre,
    eqtAd,mulE,mulEC,redC,WF,Writes,Prim.dst,etA,etS,etO,etX,etV,etAd,etBit,etK,etC1,
    etN1,etC2,etN2,cOne]
theorem noLoopT_eqtIR (ℓ aB qB:ℕ):NoLoopT (eqtIR ℓ aB qB):=by
  simp [eqtIR,eqtEnt,eqtBody,eqtLdE,eqtLd1,eqtStE,eqtSt1,mulE,NoLoopT]
theorem outs_eqtIR (ℓ aB qB t:ℕ):outs (eqtIR ℓ aB qB) t=0:=by
  simp [eqtIR,eqtEnt,eqtBody,eqtLdE,eqtLd1,eqtStE,eqtSt1,mulE,outs]
theorem cost_eqtIR (ℓ aB qB t:ℕ) (hℓ:ℓ < 64) :
    cost (eqtIR ℓ aB qB) t=12 + 2 ^ ℓ * (54 + 125 * ℓ):=by
  have a1:(toWord (2 ^ ℓ)).toNat=2 ^ ℓ:=toNat_toWord (Nat.pow_lt_pow_right (by norm_num) hℓ)
  have a2:(toWord ℓ).toNat=ℓ:=toNat_toWord (by (clear * - hℓ; omega))
  simp only [eqtIR,eqtEnt,eqtPre,eqtAd,eqtBody,eqtOm,eqtBitPs,eqtLdE,eqtLd1,eqtStE,eqtSt1,
    cost,cost_mulE,blkSteps,List.length_cons,List.length_nil,a1,a2,max_self]
  norm_num
  ring
theorem cost_eqtIR_six (aB qB t:ℕ):cost (eqtIR 6 aB qB) t=51468:=by
  rw [cost_eqtIR 6 aB qB t (by norm_num)]
  norm_num
theorem eqt_wK_one:wK 1=1:=rfl
theorem eqt_wK_zero:wK 0=0:=rfl
theorem eqt_one_sub (c₀ c₁ c₂:BF64):mkE (c₀ + 1) c₁ c₂=1 - mkE c₀ c₁ c₂:=by
  rw [CharTwo.sub_eq_add,← mkE_one,mkE_add,add_comm (1:BF64) c₀,zero_add,zero_add]
theorem eqt_bit_word {x v:ℕ} (hx:x < 2 ^ 64) (hv:v < 64) :
    XOp.and.eval (XOp.shr.eval (toWord x) (toWord v)) 1=toWord (if x.testBit v then 1 else 0):=by
  rw [shr_toWord hx hv,and_one_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) hx),bit_eq]
theorem eqt_rdE_eq {M M':Mem} {a b:ℕ} (h0:rd M' a=rd M b) (h1:rd M' (a + 1)=rd M (b + 1))
    (h2:rd M' (a + 2)=rd M (b + 2)):rdE M' a=rdE M b:=by
  simp only [rdE,rdK,h0,h1,h2]
theorem eqt_rdE_decS {c a:ℕ} (s:St) (h:c < a∨a + 3≤c):rdE (decS c s).M a=rdE s.M a :=
  eqt_rdE_eq (rd_decS (by (clear * - c a h; omega)) s) (rd_decS (by (clear * - c a h; omega)) s) (rd_decS (by (clear * - c a h; omega)) s)
theorem eqt_rd_blk {I:Array Word} {ps:List Prim} {s:St} {r:ℕ} (h : ∀ p∈ps,p.dst≠r) :
    rd (semXIR I (.blk ps) s).M r=rd s.M r:=rd_runPrims_of_not_writes h s.M
theorem eqt_mulE_frame {I:Array Word} {b:ℕ} {s:St} {i:ℕ} (hi:i < 5∨etS≤ i) :
    rd (semXIR I (mulE etA etA b) s).M i=rd s.M i:=by
  rw [mulE,sem_blk]
  refine rd_runPrims_of_not_writes (fun p hp => ?_) s.M
  have:=mulEC_dst etA etA b p hp
  simp only [etA,etS] at this hi
  (clear * - hi this; omega)
theorem eqtLd1_sem (I:Array Word) (s:St) (hM:Inv s.M) {d p x:ℕ} (hd:4≤d)
    (hdr:d < regs) (hp:4≤p) (hpr:p < regs) (hdp:d≠p) (hP:rd s.M p=toWord x)
    (hx2:x < 2 ^ 64) :
    rd (semXIR I (eqtLd1 d p) s).M d=rd s.M x ∧
    rd (semXIR I (eqtLd1 d p) s).M p=toWord (x + 1) ∧
    (∀ i,i≠d→i≠p→ rd (semXIR I (eqtLd1 d p) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtLd1 d p) s).M:=by
  obtain ⟨l1,l2,hM1⟩:=load_sem I s hM hd hdr hP hx2
  have hp1:rd (semXIR I (.load d p) s).M p=toWord x:=(l2 p (Ne.symm hdp)).trans hP
  rw [eqtLd1,semXIR_seq]
  generalize semXIR I (.load d p) s=s1 at l1 l2 hM1 hp1
  have hs1:=hM1.1
  have h1:rd s1.M cOne=1:=hM1.2 0 (by decide)
  simp only [regs] at hs1 hpr
  refine ⟨?_,?_,fun i i1 i2 => ?_,inv_sem I (P := .blk [.op .add p p cOne])
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hp) hM1⟩
  · rw [sem_blk,rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm hdp),l1]
  · rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by (clear * - hp hpr hs1; omega)),hp1,h1,add_one_toWord]
  · rw [sem_blk,rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm i2),l2 i i1]
theorem eqtLdE_sem (I:Array Word) (s:St) (hM:Inv s.M) {d p x:ℕ} (hd:4≤d)
    (hdr:d + 3≤regs) (hp:4≤p) (hpr:p < regs) (hdp:p < d∨d + 3≤p)
    (hP:rd s.M p=toWord x) (hx:regs≤x) (hx2:x + 3 < 2 ^ 64) :
    rdE (semXIR I (eqtLdE d p) s).M d=rdE s.M x ∧
    rd (semXIR I (eqtLdE d p) s).M p=toWord (x + 3) ∧
    (∀ i,(i < d∨d + 3≤ i)→i≠p→ rd (semXIR I (eqtLdE d p) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtLdE d p) s).M:=by
  simp only [regs] at hdr hpr hx
  rw [eqtLdE,semXIR_seq]
  obtain ⟨a1,a2,a3,hM1⟩:=eqtLd1_sem I s hM (d:=d) (p:=p) hd (by simp only [regs]; (clear * - hd hdr; omega))
    hp (by simp only [regs]; (clear * - hpr; omega)) (by (clear * - hdp; omega)) hP (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 d p) s=s1 at a1 a2 a3 hM1
  rw [semXIR_seq]
  obtain ⟨b1,b2,b3,hM2⟩:=eqtLd1_sem I s1 hM1 (d:=d + 1) (p:=p) (by (clear * - hd hdr; omega))
    (by simp only [regs]; (clear * - hd hdr; omega)) hp (by simp only [regs]; omega) (by (clear * - hdp; omega)) a2 (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 (d + 1) p) s1=s2 at b1 b2 b3 hM2
  obtain ⟨c1,c2,c3,hM3⟩:=eqtLd1_sem I s2 hM2 (d:=d + 2) (p:=p) (x:=x + 2) (by (clear * - hd hdr; omega))
    (by simp only [regs]; (clear * - hd hdr; omega)) hp (by simp only [regs]; omega) (by (clear * - hdp; omega)) b2 (by (clear * - hx hx2; omega))
  generalize semXIR I (eqtLd1 (d + 2) p) s2=s3 at c1 c2 c3 hM3
  refine ⟨eqt_rdE_eq ?_ ?_ ?_,c2,fun i i1 i2 => ?_,hM3⟩
  · rw [c3 d (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)),b3 d (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)),a1]
  · rw [c3 (d + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - d; omega))) (by (clear * - hdp; omega)),b1,a3 (x + 1) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega))]
  · rw [c1,b3 (x + 2) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)),a3 (x + 2) (by (clear * - hd hdr hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega))]
  · rw [c3 i (by (clear * - i1 i2; omega)) i2,b3 i (by (clear * - i1 i2; omega)) i2,a3 i (by (clear * - i1 i2; omega)) i2]
theorem eqtSt1_sem (I:Array Word) (s:St) (hM:Inv s.M) {p v x:ℕ} (hp:4 < p)
    (hpr:p < regs) (hv:v≠cTmp) (hP:rd s.M p=toWord x) (hx:regs≤x)
    (hx2:x < 2 ^ 64) (hxs:x < s.M.size) :
    rd (semXIR I (eqtSt1 p v) s).M x=rd s.M v ∧
    rd (semXIR I (eqtSt1 p v) s).M p=toWord (x + 1) ∧
    (∀ i,i≠x→i≠cTmp→i≠p→ rd (semXIR I (eqtSt1 p v) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtSt1 p v) s).M:=by
  have hpT:p≠cTmp:=by simp only [cTmp]; (clear * - hp; omega)
  have hpx:p≠x:=by simp only [regs] at hpr hx; (clear * - hp hpr hx hx2; omega)
  obtain ⟨t1,t2,hM1⟩:=store_sem I s hM hpT hv hP hx hx2 hxs
  have hp1:rd (semXIR I (.store p v) s).M p=toWord x:=(t2 p hpx hpT).trans hP
  rw [eqtSt1,semXIR_seq]
  generalize semXIR I (.store p v) s=s1 at t1 t2 hM1 hp1
  have hs1:=hM1.1
  have h1:rd s1.M cOne=1:=hM1.2 0 (by decide)
  simp only [regs] at hs1 hpr
  refine ⟨?_,?_,fun i i1 i2 i3 => ?_,inv_sem I (P := .blk [.op .add p p cOne])
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact Nat.le_of_lt hp) hM1⟩
  · rw [sem_blk,rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact hpx),t1]
  · rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by (clear * - hp hpr hs1; omega)),hp1,h1,add_one_toWord]
  · rw [sem_blk,rd_runPrims_of_not_writes (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm i3),t2 i i1 i2]
theorem eqtStE_sem (I:Array Word) (s:St) (hM:Inv s.M) {p v x:ℕ} (hp:4 < p)
    (hpr:p < regs) (hv:4 < v) (hvr:v + 3≤regs) (hpv:p < v∨v + 3≤p)
    (hP:rd s.M p=toWord x) (hx:regs≤x) (hx2:x + 3 < 2 ^ 64) (hxs:x + 3≤s.M.size) :
    rdE (semXIR I (eqtStE p v) s).M x=rdE s.M v ∧
    rd (semXIR I (eqtStE p v) s).M p=toWord (x + 3) ∧
    (∀ i,(i < x∨x + 3≤ i)→i≠cTmp→i≠p→ rd (semXIR I (eqtStE p v) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtStE p v) s).M:=by
  simp only [regs] at hpr hvr hx
  rw [eqtStE,semXIR_seq]
  obtain ⟨a1,a2,a3,hM1⟩:=eqtSt1_sem I s hM (p:=p) (v:=v) hp (by simp only [regs]; (clear * - hpr; omega))
    (by simp only [cTmp]; (clear * - hv hvr; omega)) hP (by simp only [regs]; omega) (by (clear * - hx hx2; omega)) (by (clear * - hxs; omega))
  have z1:=size_sem I (eqtSt1 p v) s
  generalize semXIR I (eqtSt1 p v) s=s1 at a1 a2 a3 hM1 z1
  rw [semXIR_seq]
  obtain ⟨b1,b2,b3,hM2⟩:=eqtSt1_sem I s1 hM1 (p:=p) (v:=v + 1) (x:=x + 1) hp
    (by simp only [regs]; (clear * - hpr; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) a2 (by simp only [regs]; (clear * - hx hx2; omega))
    (by (clear * - hx hx2; omega)) (by (clear * - hxs z1; omega))
  have z2:=size_sem I (eqtSt1 p (v + 1)) s1
  generalize semXIR I (eqtSt1 p (v + 1)) s1=s2 at b1 b2 b3 hM2 z2
  obtain ⟨c1,c2,c3,hM3⟩:=eqtSt1_sem I s2 hM2 (p:=p) (v:=v + 2) (x:=x + 2) hp
    (by simp only [regs]; (clear * - hpr; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) b2 (by simp only [regs]; (clear * - hx hx2; omega))
    (by (clear * - hx hx2; omega)) (by (clear * - hxs z1 z2; omega))
  generalize semXIR I (eqtSt1 p (v + 2)) s2=s3 at c1 c2 c3 hM3
  refine ⟨eqt_rdE_eq ?_ ?_ ?_,c2,fun i i1 i2 i3 => ?_,hM3⟩
  · rw [c3 x (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)),
      b3 x (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)),a1]
  · rw [c3 (x + 1) (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - x; omega))) (by simp only [cTmp]; (clear * - hx hx2; omega)) (by (clear * - hp hpr hx hx2; omega)),b1,
      a3 (v + 1) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega))]
  · rw [c1,b3 (v + 2) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega)),
      a3 (v + 2) (by (clear * - hv hvr hx hx2; omega)) (by simp only [cTmp]; (clear * - hv hvr; omega)) (by (clear * - hpv; omega))]
  · rw [c3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3,b3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3,a3 i (by (clear * - hp hpr hx hx2 i1 i2 i3; omega)) i2 i3]
theorem eqtOm_sem (I:Array Word) (s:St) (hM:Inv s.M) :
    rdE (semXIR I (.blk eqtOm) s).M etO=1 - rdE s.M etS ∧
    (∀ i,(i < etO∨etO + 3≤ i)→ rd (semXIR I (.blk eqtOm) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk eqtOm) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  have h1:rd s.M cOne=1:=hM.2 0 (by decide)
  refine ⟨?_,fun i hi => eqt_rd_blk (fun q hq => ?_),
    inv_sem I (by simp +decide [WF]) hM⟩
  · simp only [rdE,rdK,sem_blk,eqtOm,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,etO,etS]; (clear * - s hs; omega))) only
      [rd_set_self,rd_set_ne]
    simp only [h1,eval_xor,eval_or,BitVec.or_self,wK_xor,eqt_wK_one]
    exact eqt_one_sub _ _ _
  · simp only [eqtOm,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - hi; omega)
theorem eqtBitPs_sem (I:Array Word) (s:St) (hM:Inv s.M) {x v:ℕ} (hx:x < 2 ^ 64)
    (hv:v < 64) (hX:rd s.M etX=toWord x) (hV:rd s.M etV=toWord v) :
    rd (semXIR I (.blk eqtBitPs) s).M etBit=toWord (if x.testBit v then 1 else 0) ∧
    rd (semXIR I (.blk eqtBitPs) s).M etV=toWord (v + 1) ∧
    (∀ i,i≠etBit→i≠etV→ rd (semXIR I (.blk eqtBitPs) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk eqtBitPs) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  have h1:rd s.M cOne=1:=hM.2 0 (by decide)
  refine ⟨?_,?_,fun i i1 i2 => eqt_rd_blk (fun q hq => ?_),
    inv_sem I (by simp +decide [WF]) hM⟩
  · simp only [sem_blk,eqtBitPs,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,etBit,etV]; (clear * - s x v hs; omega))) only
      [rd_set_self,rd_set_ne]
    rw [hX,hV,h1,eqt_bit_word hx hv]
  · simp only [sem_blk,eqtBitPs,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,etBit,etV]; (clear * - s x v hs; omega))) only
      [rd_set_self,rd_set_ne]
    rw [hV,h1,add_one_toWord]
  · simp only [eqtBitPs,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - i1 i2; omega)
theorem eqtBody_sem (I:Array Word) (s:St) (hM:Inv s.M) {x v a:ℕ} {S:Ext3}
    (hx:x < 2 ^ 64) (hv:v < 64) (ha:regs≤a) (ha2:a + 3 < 2 ^ 64)
    (hX:rd s.M etX=toWord x) (hV:rd s.M etV=toWord v) (hA:rd s.M etAd=toWord a)
    (hS:rdE s.M a=S) :
    rdE (semXIR I eqtBody s).M etA=rdE s.M etA * (if x.testBit v then S else 1 - S) ∧
    rd (semXIR I eqtBody s).M etV=toWord (v + 1) ∧
    rd (semXIR I eqtBody s).M etAd=toWord (a + 3) ∧
    (∀ i,((34≤ i∧i≤etX)∨etC1≤ i)→ rd (semXIR I eqtBody s).M i=rd s.M i) ∧
    Inv (semXIR I eqtBody s).M:=by
  have hs:=hM.1
  simp only [regs] at hs ha
  rw [eqtBody,semXIR_seq]
  obtain ⟨l1,l2,l3,hM1⟩:=eqtLdE_sem I s hM (d:=etS) (p:=etAd) (x:=a) (by decide)
    (by decide) (by decide) (by decide) (by decide) hA (by simp only [regs]; (clear * - ha; omega)) ha2
  generalize semXIR I (eqtLdE etS etAd) s=s1 at l1 l2 l3 hM1
  rw [semXIR_seq]
  obtain ⟨o1,o2,hM2⟩:=eqtOm_sem I s1 hM1
  generalize semXIR I (.blk eqtOm) s1=s2 at o1 o2 hM2
  rw [semXIR_seq]
  have x2:rd s2.M etX=toWord x:=by
    rw [o2 _ (by decide),l3 _ (by decide) (by decide),hX]
  have v2:rd s2.M etV=toWord v:=by
    rw [o2 _ (by decide),l3 _ (by decide) (by decide),hV]
  obtain ⟨b1,b2,b3,hM3⟩:=eqtBitPs_sem I s2 hM2 hx hv x2 v2
  generalize semXIR I (.blk eqtBitPs) s2=s3 at b1 b2 b3 hM3
  have kS:rdE s3.M etS=S:=by
    rw [← hS,← l1]
    exact eqt_rdE_eq (by rw [b3 _ (by decide) (by decide),o2 _ (by decide)])
      (by rw [b3 _ (by decide) (by decide),o2 _ (by decide)])
      (by rw [b3 _ (by decide) (by decide),o2 _ (by decide)])
  have kO:rdE s3.M etO=1 - S:=by
    rw [← hS,← l1,← o1]
    exact eqt_rdE_eq (b3 _ (by decide) (by decide)) (b3 _ (by decide) (by decide))
      (b3 _ (by decide) (by decide))
  have kA:rdE s3.M etA=rdE s.M etA:=eqt_rdE_eq
    (by rw [b3 _ (by decide) (by decide),o2 _ (by decide),l3 _ (by decide) (by decide)])
    (by rw [b3 _ (by decide) (by decide),o2 _ (by decide),l3 _ (by decide) (by decide)])
    (by rw [b3 _ (by decide) (by decide),o2 _ (by decide),l3 _ (by decide) (by decide)])
  have keep3 : ∀ i,((34≤ i∧i≤etX)∨etC1≤ i)→ rd s3.M i=rd s.M i:=fun i hi => by
    simp only [etX,etC1] at hi
    rw [b3 i (by simp only [etBit]; (clear * - hi; omega)) (by simp only [etV]; (clear * - hi; omega)),
      o2 i (by simp only [etO]; (clear * - hi; omega)),l3 i (by simp only [etS]; (clear * - hi; omega)) (by simp only [etAd]; (clear * - hi; omega))]
  have hb0:(toWord (if x.testBit v then 1 else 0)=0) ↔ ¬ x.testBit v:=by
    by_cases h:x.testBit v
    · rw [ite_eq_left h]; exact ⟨fun e => absurd e (by decide),fun h' => absurd h h'⟩
    · rw [ite_eq_right h]; exact ⟨fun _ => h,fun _ => rfl⟩
  rw [semXIR_ite,b1]
  by_cases hbit:x.testBit v
  · rw [ite_eq_right (by rw [hb0]; exact not_not_intro hbit),ite_eq_left hbit]
    refine ⟨?_,?_,?_,fun i hi => ?_,inv_sem I (wf_mulE etA etA etS (by decide)) hM3⟩
    · rw [mulE_sem hM3 (by decide) (by decide) (by decide) (by decide),kA,kS]
    · rw [eqt_mulE_frame (by decide),b2]
    · rw [eqt_mulE_frame (by decide),b3 _ (by decide) (by decide),o2 _ (by decide),l2]
    · rw [eqt_mulE_frame (.inr (by simp only [etS,etX,etC1] at hi ⊢; (clear * - hi; omega))),keep3 i hi]
  · rw [ite_eq_left (by rw [hb0]; exact hbit),ite_eq_right hbit]
    refine ⟨?_,?_,?_,fun i hi => ?_,inv_sem I (wf_mulE etA etA etO (by decide)) hM3⟩
    · rw [mulE_sem hM3 (by decide) (by decide) (by decide) (by decide),kA,kO]
    · rw [eqt_mulE_frame (by decide),b2]
    · rw [eqt_mulE_frame (by decide),b3 _ (by decide) (by decide),o2 _ (by decide),l2]
    · rw [eqt_mulE_frame (.inr (by simp only [etS,etX,etC1] at hi ⊢; (clear * - hi; omega))),keep3 i hi]
theorem eqtPre_sem (I:Array Word) (s:St) (hM:Inv s.M) (ℓ aB:ℕ) :
    rdE (semXIR I (.blk (eqtPre ℓ aB)) s).M etA=1 ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etV=toWord 0 ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etAd=toWord (aB + 3 * 0) ∧
    rd (semXIR I (.blk (eqtPre ℓ aB)) s).M etN2=toWord ℓ ∧
    (∀ i,(i < etA∨etA + 3≤ i)→i≠etV→i≠etAd→i≠etN2 →
      rd (semXIR I (.blk (eqtPre ℓ aB)) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk (eqtPre ℓ aB)) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  refine ⟨?_,?_,?_,?_,fun i h1 h2 h3 h4 => eqt_rd_blk (fun q hq => by
      simp only [eqtPre,List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2 h3 h4; omega)),
    inv_sem I (by simp +decide [eqtPre,WF,Prim.dst,etA,etV,etAd,etN2]) hM⟩
  · simp only [rdE,rdK,sem_blk,eqtPre,runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,etA,etV,etAd,etN2]; (clear * - s hs; omega))) only
      [rd_set_self,rd_set_ne]
    rw [eqt_wK_one,eqt_wK_zero,mkE_one]
  all_goals simp only [sem_blk,eqtPre,runPrims,List.foldl,Prim.run]
  all_goals simp (disch:=first | decide | (simp only [size_set,etA,etV,etAd,etN2]; (clear * - s hs; omega)))
    only [rd_set_self,rd_set_ne] <;> rfl
theorem eqtAd_sem (I:Array Word) (s:St) (hM:Inv s.M) {x qB:ℕ}
    (hX:rd s.M etX=toWord x) :
    rd (semXIR I (.blk (eqtAd qB)) s).M etAd=toWord (qB + 3 * x) ∧
    (∀ i,i≠etAd→i≠etK→ rd (semXIR I (.blk (eqtAd qB)) s).M i=rd s.M i) ∧
    Inv (semXIR I (.blk (eqtAd qB)) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  refine ⟨?_,fun i h1 h2 => eqt_rd_blk (fun q hq => by
      simp only [eqtAd,List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2; omega)),
    inv_sem I (by simp +decide [eqtAd,WF,Prim.dst,etAd,etK]) hM⟩
  simp only [sem_blk,eqtAd,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,etAd,etK]; (clear * - s hs; omega))) only
    [rd_set_self,rd_set_ne]
  rw [hX,add_toWord,add_toWord,add_toWord]
  congr 1
  ring
theorem eqtEnt_sem (I:Array Word) (s:St) (hM:Inv s.M) {ℓ aB qB x:ℕ} {S:ℕ→Ext3}
    (hℓ:ℓ < 64) (hx:x < 2 ^ 64) (haB:regs≤aB) (haB2:aB + 3 * ℓ < 2 ^ 64)
    (hqB:regs≤qB) (hqB2:qB + 3 * x + 3 < 2 ^ 64) (hsz:qB + 3 * x + 3≤s.M.size)
    (hX:rd s.M etX=toWord x) (hS : ∀ v < ℓ,rdE s.M (aB + 3 * v)=S v) :
    rdE (semXIR I (eqtEnt ℓ aB qB) s).M (qB + 3 * x)=eqBits S ℓ x ∧
    rd (semXIR I (eqtEnt ℓ aB qB) s).M etX=toWord (x + 1) ∧
    (∀ i,(((34≤ i∧i < etX)∨etN2 < i)∧(i < qB + 3 * x∨qB + 3 * x + 3≤ i)∨i=etC1 ∨
      i=etN1)→ rd (semXIR I (eqtEnt ℓ aB qB) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtEnt ℓ aB qB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs haB hqB
  obtain ⟨p1,p2,p3,p4,p5,hM1⟩:=eqtPre_sem I s hM ℓ aB
  have z1:=size_sem I (.blk (eqtPre ℓ aB)) s
  rw [eqtEnt,semXIR_seq]
  generalize semXIR I (.blk (eqtPre ℓ aB)) s=s1 at p1 p2 p3 p4 p5 hM1 z1
  rw [semXIR_seq]
  let Q:ℕ→St→Prop:=fun j s' => Inv s'.M∧s'.M.size=s.M.size ∧
    rdE s'.M etA = ∏ v∈range j,(if x.testBit v then S v else 1 - S v) ∧
    rd s'.M etV=toWord j∧rd s'.M etAd=toWord (aB + 3 * j) ∧
    ∀ i,((34≤ i∧i≤etX)∨i=etC1∨i=etN1∨etN2 < i)→ rd s'.M i=rd s.M i
  have hE : ∀ i,i≠etC2→i≠cTmp→ rd (entryK etC2 etN2 (toWord ℓ) s1.M) i=rd s1.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have q0:Q 0 ⟨entryK etC2 etN2 (toWord ℓ) s1.M,s1.o⟩:=by
    refine ⟨by dsimp only; exact inv_entryK hM1 (by decide),by simp only [size_entryK,z1],?_,?_,?_,
      fun i hi => ?_⟩
    · dsimp only
      rw [prod_range_zero,← p1]
      exact eqt_rdE_eq (hE _ (by decide) (by decide)) (hE _ (by decide) (by decide))
        (hE _ (by decide) (by decide))
    · dsimp only; rw [hE _ (by decide) (by decide),p2]
    · dsimp only; rw [hE _ (by decide) (by decide),p3]
    · dsimp only
      simp only [etX,etC1,etN1,etN2] at hi
      rw [hE _ (by simp only [etC2]; (clear * - hi; omega)) (by simp only [cTmp]; (clear * - hi; omega)),
        p5 i (by simp only [etA]; (clear * - hi; omega)) (by simp only [etV]; (clear * - hi; omega)) (by simp only [etAd]; (clear * - hi; omega))
          (by simp only [etN2]; (clear * - hi; omega))]
  have qstep : ∀ j s',j < ℓ→Q j s'→Q (j + 1) (decS etC2 (semXIR I eqtBody s')):=by
    rintro j s' hj ⟨i1,i2,i3,i4,i5,i6⟩
    have hS':rdE s'.M (aB + 3 * j)=S j:=by
      rw [← hS j hj]
      exact eqt_rdE_eq (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
        (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
        (i6 _ (.inr (.inr (.inr (by simp only [etN2]; (clear * - haB; omega))))))
    obtain ⟨e1,e2,e3,e4,e5⟩:=eqtBody_sem I s' i1 (x:=x) (v:=j) (a:=aB + 3 * j) hx
      (by (clear * - hℓ hj; omega)) (by simp only [regs]; (clear * - haB; omega)) (by (clear * - haB2 hj; omega)) ((i6 _ (.inl (by decide))).trans hX)
      i4 i5 hS'
    have hd : ∀ i,i≠etC2→ rd (decS etC2 (semXIR I eqtBody s')).M i =
        rd (semXIR I eqtBody s').M i:=fun i h => rd_decS (Ne.symm h) _
    refine ⟨by (try dsimp only); exact inv_decS e5 (by decide),by rw [size_decS,size_sem,i2],?_,?_,?_,fun i hi => ?_⟩
    · rw [eqt_rdE_decS _ (by decide),e1,i3,prod_range_succ]
    · rw [hd _ (by decide),e2]
    · rw [hd _ (by decide),e3,show aB + 3 * j + 3=aB + 3 * (j + 1) by ring]
    · have hi':i≠etC2:=by simp only [etX,etC1,etN1,etN2,etC2] at hi ⊢; (clear * - hi; omega)
      rw [hd _ hi',e4 i (by simp only [etX,etC1,etN1,etN2] at hi ⊢; (clear * - hi hi'; omega)),i6 i hi]
  have hq:=loopK_run I eqtBody Q s1 hM1 (c:=etC2) (n:=etN2) (K:=ℓ) (by decide)
    (by decide) (by decide) p4 (by (clear * - hℓ; omega)) q0 qstep
  generalize semXIR I (.loopK etC2 etN2 (toWord ℓ) eqtBody) s1=s2 at hq
  obtain ⟨j1,j2,j3,-,-,j6⟩:=hq
  have hX2:rd s2.M etX=toWord x:=(j6 _ (.inl (by decide))).trans hX
  rw [semXIR_seq]
  obtain ⟨a1,a2,hM3⟩:=eqtAd_sem (qB:=qB) I s2 j1 hX2
  have z3:=size_sem I (.blk (eqtAd qB)) s2
  generalize semXIR I (.blk (eqtAd qB)) s2=s3 at a1 a2 hM3 z3
  rw [j2] at z3
  have hk3:rdE s3.M etA=eqBits S ℓ x:=by
    rw [show eqBits S ℓ x = ∏ v∈range ℓ,(if x.testBit v then S v else 1 - S v) from rfl,← j3]
    exact eqt_rdE_eq (a2 _ (by decide) (by decide)) (a2 _ (by decide) (by decide))
      (a2 _ (by decide) (by decide))
  rw [semXIR_seq]
  obtain ⟨c1,c2,c3,hM4⟩:=eqtStE_sem I s3 hM3 (p:=etAd) (v:=etA) (x:=qB + 3 * x)
    (by decide) (by decide) (by decide) (by decide) (by decide) a1 (by simp only [regs]; (clear * - hx hqB; omega))
    (by (clear * - hqB2; omega)) (by (clear * - hsz z1 q0 j2 z3; omega))
  generalize semXIR I (eqtStE etAd etA) s3=s4 at c1 c2 c3 hM4
  have x4:rd s4.M etX=toWord x:=by
    rw [c3 _ (by simp only [etX]; (clear * - hx hqB; omega)) (by decide) (by decide),a2 _ (by decide) (by decide),hX2]
  have hs4:=hM4.1
  simp only [regs] at hs4
  have f5 : ∀ i,i≠etX→ rd (semXIR I (.blk [.op .add etX etX cOne]) s4).M i=rd s4.M i :=
    fun i hi => eqt_rd_blk (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact Ne.symm hi)
  have g5:rd (semXIR I (.blk [.op .add etX etX cOne]) s4).M etX=toWord (x + 1):=by
    rw [sem_blk]
    simp only [runPrims,List.foldl,Prim.run]
    rw [rd_set_self (by simp only [etX]; (clear * - hs4; omega)),x4,show rd s4.M cOne=1 from hM4.2 0 (by decide),
      add_one_toWord]
  refine ⟨?_,g5,fun i hi => ?_,inv_sem I (P := .blk [.op .add etX etX cOne])
    (by simp +decide [WF]) hM4⟩
  · rw [← hk3,← c1]
    exact eqt_rdE_eq (f5 _ (by simp only [etX]; (clear * - hx hqB; omega))) (f5 _ (by simp only [etX]; (clear * - hx hqB; omega)))
      (f5 _ (by simp only [etX]; (clear * - hx hqB; omega)))
  · have hne:i≠etX∧(i < qB + 3 * x∨qB + 3 * x + 3≤ i)∧i≠cTmp∧i≠etAd∧i≠etK ∧
        ((34≤ i∧i≤etX)∨i=etC1∨i=etN1∨etN2 < i):=by
      simp only [etX,etAd,etK,cTmp,etC1,etN1,etN2] at hi ⊢; (clear * - hx hqB hi; omega)
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hne
    rw [f5 _ h1,c3 _ h2 h3 h4,a2 _ h4 h5,j6 i h6]
theorem eqtIR_sem_of (I:Array Word) (s:St) (hM:Inv s.M) {ℓ aB qB:ℕ} {S:ℕ→Ext3}
    (hℓ:ℓ < 64) (haB:regs≤aB) (haB2:aB + 3 * ℓ < 2 ^ 64) (hqB:regs≤qB)
    (hqB2:qB + 3 * 2 ^ ℓ < 2 ^ 64) (hsz:qB + 3 * 2 ^ ℓ≤s.M.size)
    (hdisj:aB + 3 * ℓ≤qB∨qB + 3 * 2 ^ ℓ≤aB)
    (hS : ∀ v < ℓ,rdE s.M (aB + 3 * v)=S v) :
    (∀ x < 2 ^ ℓ,rdE (semXIR I (eqtIR ℓ aB qB) s).M (qB + 3 * x)=eqBits S ℓ x) ∧
    (∀ i,((34≤ i∧i < etX)∨etN2 < i)→(i < qB∨qB + 3 * 2 ^ ℓ≤ i) →
      rd (semXIR I (eqtIR ℓ aB qB) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtIR ℓ aB qB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs haB hqB
  have hP:2 ^ ℓ < 2 ^ 64:=Nat.pow_lt_pow_right (by norm_num) hℓ
  have r0:rd (semXIR I (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))]) s).M etX=toWord 0 ∧
      rd (semXIR I (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))]) s).M etN1 =
        toWord (2 ^ ℓ):=by
    simp only [sem_blk,runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_⟩
    · simp (disch:=first | decide | (simp only [size_set,etX,etN1]; (clear * - s ℓ aB qB hs; omega))) only
        [rd_set_self,rd_set_ne]
      rfl
    · simp (disch:=first | decide | (simp only [size_set,etX,etN1]; (clear * - s ℓ aB qB hs; omega))) only [rd_set_self]
  have k0 : ∀ i,i≠etX→i≠etN1 →
      rd (semXIR I (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))]) s).M i=rd s.M i :=
    fun i h1 h2 => eqt_rd_blk (fun q hq => by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> simp only [Prim.dst] <;> (clear * - h1 h2; omega))
  have hM0:=inv_sem I (P := .blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))])
    (by simp +decide [WF,Prim.dst,etX,etN1]) hM
  have z0:=size_sem I (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))]) s
  rw [eqtIR,semXIR_seq]
  generalize semXIR I (.blk [.const etX 0,.const etN1 (toWord (2 ^ ℓ))]) s=s0 at r0 k0 hM0 z0
  obtain ⟨x0,n0⟩:=r0
  let P:ℕ→St→Prop:=fun j s' => Inv s'.M∧s'.M.size=s.M.size∧rd s'.M etX=toWord j ∧
    (∀ x < j,rdE s'.M (qB + 3 * x)=eqBits S ℓ x) ∧
    ∀ i,((34≤ i∧i < etX)∨etN2 < i)→(i < qB∨qB + 3 * j≤ i)→ rd s'.M i=rd s.M i
  have hE : ∀ i,i≠etC1→i≠cTmp →
      rd (entryK etC1 etN1 (toWord (2 ^ ℓ)) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have p0:P 0 ⟨entryK etC1 etN1 (toWord (2 ^ ℓ)) s0.M,s0.o⟩:=by
    refine ⟨by dsimp only; exact inv_entryK hM0 (by decide),by simp only [size_entryK,z0],?_,
      fun x hx => absurd hx (Nat.not_lt_zero _),fun i hi _ => ?_⟩
    · dsimp only; rw [hE _ (by decide) (by decide),x0]
    · dsimp only
      simp only [etX,etN2] at hi
      rw [hE _ (by simp only [etC1]; omega) (by simp only [cTmp]; omega),
        k0 _ (by simp only [etX]; omega) (by simp only [etN1]; omega)]
  have step : ∀ j s',j < 2 ^ ℓ→P j s' →
      P (j + 1) (decS etC1 (semXIR I (eqtEnt ℓ aB qB) s')):=by
    rintro j s' hj ⟨i1,i2,i3,i4,i5⟩
    have hS' : ∀ v < ℓ,rdE s'.M (aB + 3 * v)=S v:=fun v hv => by
      rw [← hS v hv]
      exact eqt_rdE_eq (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
        (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
        (i5 _ (.inr (by simp only [etN2]; (clear * - haB; omega))) (by (clear * - hℓ hdisj hj hv; omega)))
    obtain ⟨e1,e2,e3,e4⟩:=eqtEnt_sem I s' i1 (ℓ:=ℓ) (aB:=aB) (qB:=qB) (x:=j) (S:=S)
      hℓ (by (clear * - hqB hqB2 hP hj; omega)) (by simp only [regs]; omega) haB2 (by simp only [regs]; (clear * - hqB; omega)) (by (clear * - hqB2 hj; omega))
      (by rw [i2]; (clear * - hsz z0 p0 hj i2; omega)) i3 hS'
    have hd : ∀ i,i≠etC1→ rd (decS etC1 (semXIR I (eqtEnt ℓ aB qB) s')).M i =
        rd (semXIR I (eqtEnt ℓ aB qB) s').M i:=fun i h => rd_decS (Ne.symm h) _
    refine ⟨by (try dsimp only); exact inv_decS e4 (by decide),by rw [size_decS,size_sem,i2],by rw [hd _ (by decide),e2],
      fun x hx => ?_,fun i hi hi2 => ?_⟩
    · rw [eqt_rdE_decS _ (by simp only [etC1]; (clear * - hqB; omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
      · rw [← i4 x h]
        exact eqt_rdE_eq (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)),by (clear * - h; omega)⟩))
          (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)),by (clear * - h; omega)⟩))
          (e3 _ (.inl ⟨.inr (by simp only [etN2]; (clear * - hqB; omega)),by (clear * - h; omega)⟩))
      · exact e1
    · rw [hd _ (by simp only [etC1,etX,etN2] at hi ⊢; (clear * - hqB hqB2 hP hj hi hi2; omega)),e3 _ (.inl ⟨hi,by (clear * - hqB hqB2 hP hj hi2; omega)⟩),
        i5 i hi (by (clear * - hi2; omega))]
  have:=loopK_run I (eqtEnt ℓ aB qB) P s0 hM0 (c:=etC1) (n:=etN1) (K:=2 ^ ℓ) (by decide)
    (by decide) (by decide) n0 hP p0 step
  exact ⟨this.2.2.2.1,fun i hi hi2 => this.2.2.2.2 i hi hi2,this.1⟩
theorem eqtIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {ℓ aB qB:ℕ}
    (hℓ:ℓ < 64) (haB:regs≤aB) (haB2:aB + 3 * ℓ < 2 ^ 64) (hqB:regs≤qB)
    (hqB2:qB + 3 * 2 ^ ℓ < 2 ^ 64) (hsz:qB + 3 * 2 ^ ℓ≤s.M.size)
    (hdisj:aB + 3 * ℓ≤qB∨qB + 3 * 2 ^ ℓ≤aB) :
    (∀ x < 2 ^ ℓ,rdE (semXIR I (eqtIR ℓ aB qB) s).M (qB + 3 * x) =
      eqBits (fun v => rdE s.M (aB + 3 * v)) ℓ x) ∧
    (∀ i,((34≤ i∧i < etX)∨etN2 < i)→(i < qB∨qB + 3 * 2 ^ ℓ≤ i) →
      rd (semXIR I (eqtIR ℓ aB qB) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtIR ℓ aB qB) s).M :=
  eqtIR_sem_of I s hM hℓ haB haB2 hqB hqB2 hsz hdisj fun _ _ => rfl
theorem eqtIR_eqA (I:Array Word) (s:St) (hM:Inv s.M) {aB qB:ℕ} (haB:regs≤aB)
    (haB2:aB + 18 < 2 ^ 64) (hqB:regs≤qB) (hqB2:qB + 192 < 2 ^ 64)
    (hsz:qB + 192≤s.M.size) (hdisj:aB + 18≤qB∨qB + 192≤aB) :
    (∀ l < 64,rdE (semXIR I (eqtIR 6 aB qB) s).M (qB + 3 * l) =
      eqA (fun v => rdE s.M (aB + 3 * v)) l) ∧
    (∀ i,regs≤ i→(i < qB∨qB + 192≤ i)→ rd (semXIR I (eqtIR 6 aB qB) s).M i=rd s.M i) ∧
    Inv (semXIR I (eqtIR 6 aB qB) s).M:=by
  obtain ⟨h1,h2,h3⟩:=eqtIR_sem I s hM (ℓ:=6) (aB:=aB) (qB:=qB) (by norm_num) haB
    (by (clear * - haB2; omega)) hqB (by (clear * - hqB2; omega)) (by (clear * - hsz; omega)) (by (clear * - hdisj; omega))
  exact ⟨fun l hl => h1 l (by (clear * - hl; omega)),fun i hi hi2 =>
    h2 i (.inr (lt_of_lt_of_le (by decide) hi)) (by (clear * - hi2; omega)),h3⟩
theorem eqt_bits_ctl (S:ℕ→Ext3) :
    eqBits S 2 1=S 0 * (1 - S 1)∧eqBits S 2 2=(1 - S 0) * S 1:=by
  have b1:Nat.testBit 1 0=true:=rfl
  have b2:Nat.testBit 1 1=false:=rfl
  have b3:Nat.testBit 2 0=false:=rfl
  have b4:Nat.testBit 2 1=true:=rfl
  constructor <;> simp [eqBits,bitSel,prod_range_succ,b1,b2,b3,b4]
end Lvm.X
end

-- LvmXDecBr.lean
section
namespace Lvm.X
open Finset Lvm.Nb CompPoly.Extension BF64
theorem mkE_sum {ι:Type*} (s:Finset ι) (a b c:ι→BF64) :
    ∑ i∈s,mkE (a i) (b i) (c i)=mkE (∑ i∈s,a i) (∑ i∈s,b i) (∑ i∈s,c i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkE_zero]
  | insert x s hx ih => rw [sum_insert hx,sum_insert hx,sum_insert hx,sum_insert hx,ih,mkE_add]
theorem mkE_mul_ofK (a b c k:BF64):mkE a b c * ofK k=mkE (a * k) (b * k) (c * k):=by
  rw [ofK,← mkE_base,mkE_smul]
theorem foldAt_coords (α:ℕ→Ext3) (wd:ℕ→ℕ→BF64) (q:ℕ) (e:ℕ→ℕ→BF64)
    (he : ∀ l < 64,eqA α l=mkE (e 0 l) (e 1 l) (e 2 l)) :
    foldAt α wd q=mkE (∑ l∈range 64,e 0 l * rowW wd l q) (∑ l∈range 64,e 1 l * rowW wd l q)
      (∑ l∈range 64,e 2 l * rowW wd l q):=by
  rw [foldAt,← mkE_sum]
  exact sum_congr rfl fun l hl => by rw [he l (mem_range.1 hl),mkE_mul_ofK]
theorem agreeP_iff {M:Mem} {wB qB eB q:ℕ} (wd:ℕ→ℕ→BF64) (α f₁:ℕ→Ext3)
    (hq:q < 2 ^ 15)
    (hW : ∀ q < 2 ^ 15,∀ t < 64,rdK M (wB + 64 * q + t)=wd q t)
    (hQ : ∀ l < 64,rdE M (qB + 3 * l)=eqA α l)
    (hE : ∀ q < 2 ^ 15,enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    AgreeP M wB qB eB q↔foldAt α wd q=enc0 f₁ q:=by
  have hF:foldAt α wd q=mkE (foldPM M wB qB q 0 64) (foldPM M wB qB q 1 64)
      (foldPM M wB qB q 2 64):=by
    rw [foldAt_coords α wd q (fun c l => rdK M (qB + 3 * l + c))
      (fun l hl => by rw [← hQ l hl]; rfl)]
    have e : ∀ c,∑ l∈range 64,rdK M (qB + 3 * l + c) * rowW wd l q=foldPM M wB qB q c 64 :=
      fun c => sum_congr rfl fun l hl => by
        rw [rowW,hW q hq (63 - l) (by have:=mem_range.1 hl; omega)]
    rw [e 0,e 1,e 2]
  rw [hF,hE q hq]
  constructor
  · rintro ⟨h0,h1,h2⟩
    show mkE _ _ _=mkE _ _ _
    rw [← h0,← h1,← h2]; rfl
  · intro h
    obtain ⟨h0,h1,h2⟩:=mkE_inj h
    exact ⟨h0.symm,h1.symm,h2.symm⟩
theorem agreeM_eq_filter {M:Mem} {wB qB eB n:ℕ} (wd:ℕ→ℕ→BF64) (α f₁:ℕ→Ext3)
    (hn:n≤2 ^ 15)
    (hW : ∀ q < 2 ^ 15,∀ t < 64,rdK M (wB + 64 * q + t)=wd q t)
    (hQ : ∀ l < 64,rdE M (qB + 3 * l)=eqA α l)
    (hE : ∀ q < 2 ^ 15,enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    agreeM M wB qB eB n=(List.range n).filter fun q => decide (foldAt α wd q=enc0 f₁ q):=by
  unfold agreeM
  refine List.filter_congr fun q hq => ?_
  exact decide_eq_decide.2 (agreeP_iff wd α f₁ (by have:=List.mem_range.1 hq; omega) hW hQ hE)
theorem agreeM_eq_agreeL {M:Mem} {wB qB eB:ℕ} (wd:ℕ→ℕ→BF64) (α f₁:ℕ→Ext3)
    (hW : ∀ q < 2 ^ 15,∀ t < 64,rdK M (wB + 64 * q + t)=wd q t)
    (hQ : ∀ l < 64,rdE M (qB + 3 * l)=eqA α l)
    (hE : ∀ q < 2 ^ 15,enc0 f₁ q =
      mkE (rdK M (eB + q)) (rdK M (eB + 2 ^ 15 + q)) (rdK M (eB + 2 * 2 ^ 15 + q))) :
    agreeM M wB qB eB (2 ^ 15)=agreeL wd α f₁ :=
  agreeM_eq_filter wd α f₁ le_rfl hW hQ hE
end Lvm.X
end

-- LvmXDecIR4.lean
section
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXFwd.lean@8bff272b (section G6_FRXBfly:
-- bflyIR_decode, as `bflyIR_decode`).
-- New for lvm (WP-13b): the table and the NTTs composed (`wtab_bflyIR_coeffs`,
-- `wtab_fwdIR_enc`) and the link to the pure decoder `LvmXDec.decWord` (`bflyIR_decWord`).
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
end Lvm.X
end
section
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
attribute [local irreducible] entryK storeM
                        def tbB (dB:ℕ):ℕ:=dB
                             def qB (dB:ℕ):ℕ:=dB + 256
                         def okB (dB:ℕ):ℕ:=dB + 512
                                  def wbB (dB:ℕ):ℕ:=dB + 2 ^ 13
                                    def ebB (dB:ℕ):ℕ:=dB + 2 ^ 14
                           def agB (dB:ℕ):ℕ:=dB + 2 ^ 15
                                 def encB (dB:ℕ):ℕ:=dB + 2 ^ 16
                                                def oB (dB:ℕ):ℕ:=dB + 2 ^ 19
                                                              def mB (dB:ℕ):ℕ:=dB + 2 ^ 20
                 def rOk:ℕ:=251
                      def zT:ℕ:=252
                def zK:ℕ:=253
                               def zC:ℕ:=254
                  def zN:ℕ:=255
def encC (dB fB c:ℕ):XIR :=
  .seq (mcpIR (2 ^ 13) (fB + c) 3 (encB dB + c * 2 ^ 15))
    (.seq (zeroIR (2 ^ 15 - 2 ^ 13) (encB dB + c * 2 ^ 15 + 2 ^ 13))
      (.seq (.blk [.const rA0 (toWord (encB dB + c * 2 ^ 15))]) (fwdIR 15 (tbB dB))))
def encIR (dB fB:ℕ):XIR := .seq (encC dB fB 0) (.seq (encC dB fB 1) (encC dB fB 2))
def bflyRow (dB:ℕ):XIR :=
  .seq (.blk [.const zK (toWord (2 ^ 13)),.op .mul rA0 zT zK,.const zK (toWord (oB dB)),
      .op .add rA0 rA0 zK]) (.seq (bflyIR 13 (tbB dB)) (.blk [.op .add zT zT cOne]))
def bflyAll (dB:ℕ):XIR :=
  .seq (.blk [.const zT 0,.const zN 64]) (.loopK zC zN 64 (bflyRow dB))
def okIR (dB:ℕ):XIR :=
  .seq (.blk [.const zK (toWord (2 ^ 13)),.op .ltu rOk gCnt zK,.op .xor rOk rOk cOne,
    .const zK (toWord (okB dB))]) (.store zK rOk)
def decTail (dB wB:ℕ):XIR :=
  .seq (baryIR (2 ^ 13) 64 (agB dB) (wbB dB) (ebB dB) wB 64 (oB dB))
    (.seq (bflyAll dB) (rowsIR (oB dB) (mB dB)))
theorem cost_encC (dB fB c t:ℕ):cost (encC dB fB c) t=90522053:=by
  simp only [encC,cost,cost_mcpIR _ _ _ _ _ (show 2 ^ 13 < 2 ^ 64 by norm_num),
    cost_zeroIR _ _ _ (show 2 ^ 15 - 2 ^ 13 < 2 ^ 64 by norm_num),cost_fwdIR_15,blkSteps,
    List.length_cons,List.length_nil]
  norm_num
theorem cost_bflyAll (dB t:ℕ):cost (bflyAll dB) t=1250709900:=by
  simp only [bflyAll,bflyRow,cost,cost_bflyIR_13,blkSteps,List.length_cons,List.length_nil]
  norm_num
end Lvm.X
end
section
namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
attribute [local irreducible] entryK storeM
theorem bflyIR_nw_hi (ℓ tb:ℕ) {r:ℕ} (hr:187≤r) : ¬ Writes (bflyIR ℓ tb) r:=by
  intro hw
  simp only [bflyIR,lvlStep,levelIR,pairBody,pairPs,alphaIR,alphaBody,arithIR,addK,mulK,
    mulKC,redC,Writes,Prim.dst,List.mem_cons,List.mem_nil_iff,List.cons_append,
    List.nil_append,exists_eq_or_imp,exists_eq_left,or_false,false_or] at hw
  simp only [rLv,rTr,rN3,rC3,rQ,rP2,rN1,rC1,uT1,uX,uT2,rBs,rAL,rAH,rA0,rBit,uI,
    rTa,rN2,rC2,fAl,fG,fU,fW,fH,fT,fN,cTmp] at hw
  omega
end Lvm.X
end
section
namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
attribute [local irreducible] entryK storeM
def decIR (dB wB aB fB:ℕ):XIR :=
  .seq (wtabIR (tbB dB)) (.seq (eqtIR 6 aB (qB dB)) (.seq (encIR dB fB)
    (.seq (agreeIR wB (qB dB) (encB dB) (agB dB)) (.seq (okIR dB) (.ite rOk (decTail dB wB) (.blk []))))))
theorem coeffsAt_congr {L M:Type*} [Field L] [Field M] [Algebra L M] (pt:ℕ→L) (N:ℕ) :
    ∀ ℓ s (y y':ℕ→M),(∀ j < 2 ^ ℓ,y j=y' j) →
      ∀ x < 2 ^ ℓ,coeffsAt pt N ℓ s y x=coeffsAt pt N ℓ s y' x
  | 0,_,_,_,h,x,hx => by simp only [coeffsAt]; exact h x hx
  | ℓ + 1,s,y,y',h,x,hx => by
    have hp:2 ^ (ℓ + 1)=2 ^ ℓ + 2 ^ ℓ:=by rw [pow_succ]; ring
    have hu:=coeffsAt_congr pt N ℓ s y y' (fun j hj => h j (by omega))
    have hw:=coeffsAt_congr pt N ℓ (s + 2 ^ ℓ) (fun j => y (2 ^ ℓ + j)) (fun j => y' (2 ^ ℓ + j))
      (fun j hj => h _ (by omega))
    simp only [coeffsAt]
    split_ifs with hx'
    · rw [hu x hx',hw x hx']
    · rw [hu _ (by omega),hw _ (by omega)]
theorem getD_take_lt {L:List ℕ} {n t:ℕ} (ht:t < n):(L.take n).getD t 0=L.getD t 0:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt ht]
theorem eqA_congr {α α':ℕ→Ext3} (h : ∀ i < 6,α i=α' i) (l:ℕ):eqA α l=eqA α' l:=by
  simp only [eqA,eqBits,bitSel]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i (mem_range.1 hi)]
end Lvm.X
end
namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
attribute [local irreducible] entryK storeM
theorem rdE_congr {M M':Mem} {a:ℕ} (h : ∀ k < 3,rd M' (a + k)=rd M (a + k)) :
    rdE M' a=rdE M a:=by
  simp only [rdE,rdK]
  rw [show a=a + 0 from rfl,h 0 (by norm_num),h 1 (by norm_num),h 2 (by norm_num)]
theorem bW_xor_one (b:Bool):bW b ^^^ 1=bW (!b):=by cases b <;> decide
end Lvm.X
end

-- LvmXDecCost.lean
section
namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
theorem wf_decIR (dB wB aB fB:ℕ):WF (decIR dB wB aB fB):=by
  have h1:=wf_wtabIR (tbB dB)
  have h2:=wf_eqtIR 6 aB (qB dB)
  have h3:=fun c => wf_mcpIR (2 ^ 13) (fB + c) 3 (encB dB + c * 2 ^ 15)
  have h4:=fun c => wf_zeroIR (2 ^ 15 - 2 ^ 13) (encB dB + c * 2 ^ 15 + 2 ^ 13)
  have h5:=wf_fwdIR 15 (tbB dB)
  have h6:=wf_agreeIR wB (qB dB) (encB dB) (agB dB)
  have h7:=wf_baryIR (2 ^ 13) 64 (agB dB) (wbB dB) (ebB dB) wB 64 (oB dB)
  have h8:=wf_bflyIR 13 (tbB dB)
  have h9:=wf_rowsIR (oB dB) (mB dB)
  have n8:=bflyIR_nw_hi 13 (tbB dB) (r:=zC) (by decide)
  simp only [decIR,encIR,encC,okIR,decTail,bflyAll,bflyRow,WF,Writes,Prim.dst,h1,h2,
    h3,h4,h5,h6,h7,h8,h9,n8,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,forall_eq,
    exists_eq_or_imp,exists_eq_left,or_false,false_or,true_and,and_true]
  simp +decide [rA0,zK,rOk,zT,zN,zC,cTmp,regs]
theorem noLoopT_decIR (dB wB aB fB:ℕ):NoLoopT (decIR dB wB aB fB):=by
  simp only [decIR,encIR,encC,okIR,decTail,bflyAll,bflyRow,NoLoopT,noLoopT_wtabIR,
    noLoopT_eqtIR,noLoopT_mcpIR,noLoopT_zeroIR,noLoopT_fwdIR,noLoopT_agreeIR,noLoopT_baryIR,
    noLoopT_bflyIR,noLoopT_rowsIR,and_self]
theorem outs_decIR (dB wB aB fB t:ℕ):outs (decIR dB wB aB fB) t=0:=by
  simp only [decIR,encIR,encC,okIR,decTail,bflyAll,bflyRow,outs,outs_wtabIR,outs_eqtIR,
    outs_mcpIR,outs_zeroIR,outs_fwdIR,outs_agreeIR,outs_baryIR,outs_bflyIR,outs_rowsIR]
  norm_num
theorem cost_decIR (dB wB aB fB t:ℕ):cost (decIR dB wB aB fB) t=265710864928:=by
  simp only [decIR,encIR,okIR,decTail,cost,cost_wtabIR,cost_eqtIR_six,cost_encC,
    cost_agreeIR,cost_baryIR_lvm,cost_bflyAll,cost_rowsIR,blkSteps,List.length_cons,
    List.length_nil]
  norm_num
def hasOut:XIR→Bool
  | .out _ => true
  | .seq p q => hasOut p || hasOut q
  | .ite _ p q => hasOut p || hasOut q
  | .loopK _ _ _ b => hasOut b
  | .loopT _ _ _ b => hasOut b
  | _ => false
theorem iterL_o {f:St→St} {c:ℕ} (hf : ∀ s,(f s).o=s.o) :
    ∀ k s,(iterL f c k s).o=s.o
  | 0,_ => rfl
  | k + 1,s => (iterL_o hf k _).trans (hf s)
theorem sem_o (I:Array Word) : ∀ (P:XIR) (s:St),hasOut P=false→(semXIR I P s).o=s.o
  | .blk _,_,_ => rfl
  | .load ..,_,_ => rfl
  | .store ..,_,_ => rfl
  | .input ..,_,_ => rfl
  | .out _,_,h => by simp [hasOut] at h
  | .seq p q,s,h => by
    simp only [hasOut,Bool.or_eq_false_iff] at h
    rw [semXIR_seq,sem_o I q _ h.2,sem_o I p s h.1]
  | .ite c p q,s,h => by
    simp only [hasOut,Bool.or_eq_false_iff] at h
    rw [semXIR_ite]; split
    · exact sem_o I q s h.2
    · exact sem_o I p s h.1
  | .loopK c n K b,s,h => by
    simp only [semXIR]; exact iterL_o (fun s' => sem_o I b s' h) _ _
  | .loopT c n cap b,s,h => by
    simp only [semXIR]; exact iterL_o (fun s' => sem_o I b s' h) _ _
theorem sizeIR_decIR (dB wB aB fB:ℕ):sizeIR (decIR dB wB aB fB)=4767:=by
  simp only [KeepC,KeepF,ReadsOut,aBody,addr1Ps,addrPs,agreeIR,agreeM,alphaBody,alphaIR,appendIR,arithIR,baryIR,baryValK,baseP,bflyAll,bflyIR,bflyRow,cBody,decIR,decTail,djK,eAtK,eBody,ellK,encC,encIR,eqtAd,eqtBitPs,eqtBody,eqtEnt,eqtIR,eqtLd1,eqtLdE,eqtOm,eqtPre,eqtSt1,eqtStE,fPre,fStep,farithIR,flevelIR,foldIR,foldPM,fpairBody,fwdIR,fwdTop,hiP,laneBody,levelIR,loP,lvlStep,macC,mcpBody,mcpIR,mcpLoop,msgRow,okIR,pairBody,pairOf,pairPs,posBody,row0Body,row0IR,rowBody,rowIR,rowsIR,sBody,testIR,wInner,wgtK,wtBody,wtIR,wtabIR,yIR,zeroBody,zeroIR,mulK,addK,invK,mulE,sizeIR,blkSteps,len_mulKC,len_invKC,len_mulEC,
    List.length_cons,List.length_nil,List.length_append,List.length_map,List.length_range]
  norm_num
end Lvm.X
end
