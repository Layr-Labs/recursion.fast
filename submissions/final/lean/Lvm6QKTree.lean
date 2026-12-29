import Lvm6QKLink
import Lvm6QKLayAlg
import Lvm6QKLayKit

-- Lvm6QKSpHead.lean
section
-- New for lvm6 (WP CB). CB-2's front: the sponge caller's reads before the layers (§T caller,
-- §6.3 rows 6–7) and leanVM's first claim at the sponge's instance point, with the HAR.

set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c:Ctx} {M:Mem}
abbrev SpHeadV:Type:=List E2 × List E2 × List E2 × E2
def sA1 (h a:ℕ):ℕ:=a + 10 * h
def sA2 (h a:ℕ):ℕ:=sA1 h a + 50
structure SpHeadC where
  r:List C2
  v:List C2
  sl:List C2
  cst:C2
  lanes:List C2
  mu:List C2
  value:C2
def spHeadProgMulti (h:ℕ):VerifierProgram SpHeadV :=
  e2Samples gC1 h >>= fun r ↦ e2Reads 25 >>= fun v ↦ gPoint Lvm6.KB.gSegB 7 >>= fun sl ↦ e2Read >>= fun cst ↦
  pure (r,v,sl,cst)
def spRestMulti (h:ℕ) (x:SpHeadV):VerifierProgram SpOut :=
  Lvm6.KB.layers6Multi h (List.range 3)
    (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2) >>= fun claim ↦
  sumcheckE2 gC2 x.2.2.2 3 (List.replicate 8 none) >>= fun om ↦
  e2Read >>= fun cout ↦
  VerifierProgram.require (Lvm6.KB.midWtB (x.2.2.1.take 3) (x.2.2.1.drop 3) om.1 * cout=om.2) >>= fun _ ↦
  Lvm6.KB.spongeEnd6Multi h claim >>= fun en ↦
  pure (x.1,x.2.1,(⟨x.2.2.1,x.2.2.2,claim,om.1,cout⟩,en))
theorem spCaller6Multi_head (h:ℕ):Lvm6.KB.spCaller6Multi h=spHeadProgMulti h >>= spRestMulti h:=by
  simp only [Lvm6.KB.spCaller6Multi,Lvm6.KB.spongeCore6Multi,Lvm6.KB.kHead6Multi,spHeadProgMulti,
    spRestMulti,bind_assoc,pure_bind]
def spHeadItemsMulti (h:ℕ):List Item:=rep h [.G 1] ++ ([.E 25] ++ ([.G 4,.D 7] ++ [.E 1]))
def sA3Multi (h a:ℕ):ℕ:=sA2 h a + 73
def spHeadValsMulti (M:Mem) (h a:ℕ):SpHeadV :=
  (gdraws M a h,scal M (sA1 h a) 25,ev2 M (ld2 (sA2 h a + 1)) :: draws M (sA2 h a + 10) 7,
    ev2 M (ld2 (sA3Multi h a)))
theorem runs_spHeadMulti (M:Mem) (h a:ℕ) :
    Runs M (layItems (spHeadItemsMulti h) a) (spHeadProgMulti h) (· = spHeadValsMulti M h a):=by
  unfold spHeadItemsMulti spHeadProgMulti
  simp only [layItems_append,layEnd_repG]
  refine runs_bind (runs_e2Samples M (by norm_num) h a) fun r hr ↦ runs_bind (runs_e2Reads' M 25 _)
    fun v hv ↦ runs_bind (runs_gPoint M (by norm_num) _ _) fun sl hsl ↦ ?_
  rw [show ∀ x,layItems [V.Item.E 1] x=layItems [V.Item.E 1] x ++ [] from fun _ ↦ (List.append_nil _).symm]
  refine runs_bind (runs_e2Read' M _) fun cst hcst ↦ runs_pure ?_
  rw [hr,hv,hsl,hcst]
  rfl
def spHeadGMulti (h a:ℕ):BM SpHeadC :=
  let r:=(List.range h).map fun i ↦ ld2 (a + 1 + 10 * i)
  let v:=(List.range 25).map fun i ↦ ld2 (sA1 h a + 2 * i)
  let sl:=ld2 (sA2 h a + 1) :: (List.range 7).map fun i ↦ ld2 (sA2 h a + 10 + 9 * i)
  let cst:=ld2 (sA3Multi h a)
  g2Zero cst >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] (sl.drop 3) >>= fun lanes ↦
  g2EqTab z [one] (sl.take 3) >>= fun segs ↦
  g2Dot z ((lanes.take 25).zip v) >>= fun dot ↦
  g2Mul (segs.getD 7 z) dot cst >>= fun value ↦
  pure ⟨r,v,sl,cst,lanes,[],value⟩
def SpHeadRepMulti (M:Mem) (o:SpHeadC) (x:SpHeadV):Prop :=
  o.r.map (ev2 M)=x.1∧o.v.map (ev2 M)=x.2.1∧o.sl.map (ev2 M)=x.2.2.1∧ev2 M o.cst=x.2.2.2 ∧
    o.lanes.map (ev2 M)=eqKernelF (x.2.2.1.drop 3) ∧
    o.mu.map (ev2 M)=(Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2).mu ∧
    ev2 M o.value=(Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2).value
theorem spHeadMulti_runs (h a:ℕ) :
    Hs c M (spHeadGMulti h a) fun o ↦
      Runs M (layItems (spHeadItemsMulti h) a) (spHeadProgMulti h) (SpHeadRepMulti M o):=by
  unfold spHeadGMulti
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦ ?_
  rw [hz,add_zero] at hone
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes ↦
    hs_bind (hs_g2EqTab hz [one] _) fun segs hsegs ↦
    hs_bind (hs_g2Dot _ _) fun dot hdot ↦
    hs_bind (hs_g2Mul _ _ _) fun value hvalue ↦
      hs_pure (runs_mono (runs_spHeadMulti M h a) fun x hx ↦ ?_)
  subst hx
  have hlan:=eqTab_ev2 hone _ hlanes
  have hseg:=eqTab_ev2 hone _ hsegs
  have hsl:(ld2 (sA2 h a + 1) :: List.map (fun i ↦ ld2 (sA2 h a + 10 + 9 * i))
      (List.range 7)).map (ev2 M)=(spHeadValsMulti M h a).2.2.1:=by
    simp [spHeadValsMulti,draws,List.map_map]
  have hv:(List.map (fun i ↦ ld2 (sA1 h a + 2 * i)) (List.range 25)).map (ev2 M) =
      scal M (sA1 h a) 25:=by simp [scal,List.map_map]
  have hr:(List.map (fun i ↦ ld2 (a + 1 + 10 * i)) (List.range h)).map (ev2 M)=gdraws M a h:=by
    simp [gdraws,List.map_map]
  refine ⟨hr,hv,hsl,rfl,?_,rfl,?_⟩
  · rw [hlan,List.map_drop,hsl]
  · have hseg7:ev2 M (segs.getD 7 z)=(eqKernelF ((spHeadValsMulti M h a).2.2.1.take 3)).getD 7 0:=by
      rw [← hsl,← List.map_take,← hseg,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases segs[7]? <;> simp [ev2,hz]
    rw [ev2,hvalue,FE2.toE2_add,FE2.fe2_mul_eq,hdot,hz,zero_add,ev2_sum,List.map_map]
    simp only [Lvm6.KB.firstClaimB,dotF]
    rw [foldl_add_eq_sum,zero_add]
    have hm:(FE2.toE2 ∘ fun e:C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2:=by
      funext e; simp [ev2,FE2.fe2_mul_eq]
    rw [hm,zip_map_mul,List.map_take,hlan,List.map_drop,hsl,hv,
      show FE2.toE2 ((segs.getD 7 z).val M)=ev2 M (segs.getD 7 z) from rfl,hseg7]
    rw [add_comm]
    rfl
end Lvm6.QK
end

-- Lvm6QKEndAlg.lean
section
set_option autoImplicit false
namespace Lvm6.QK.En
open Lvm Lvm.E2V Lvm.Q1 Finset
open Lvm6.K
open LeanVM.Parameters (E2)
section
variable {F:Type} [Field F]
def lanePairs (l:ℕ):List (ℕ × ℕ) :=
  (Lvm.keccakPi l,Lvm.Q1.rho l) ::
    ((List.range 5).map (fun y ↦ (Lvm.keccakPi ((l % 5 + 1) % 5 + 5 * y),
        Lvm.Q1.rho ((l % 5 + 1) % 5 + 5 * y))) ++
      (List.range 5).map (fun y ↦ (Lvm.keccakPi ((l % 5 + 4) % 5 + 5 * y),
        (Lvm.Q1.rho ((l % 5 + 4) % 5 + 5 * y) + 1) % 64)))
theorem laneForm_pairs (B:List F) (R:ℕ→F) (l:ℕ) :
    laneFormF B R l=((lanePairs l).map fun p ↦ B.getD p.1 0 * R p.2).sum:=by
  simp only [laneFormF,lanePairs,sumF_eq_sum,List.map_cons,List.map_append,List.map_map,
    List.sum_cons,List.sum_append,Function.comp_def,add_assoc]
def uHi (s:List F) (z:ℕ):F:=if 8≤z then s.getD (z - 8) 0 else 0
def uLo (s:List F) (z:ℕ):F:=if z < 8 then s.getD (z + 56) 0 else 0
def uS (s:List F) (z:ℕ):F:=s.getD z 0
theorem rotSum_mod' (u A:ℕ→F) (t:ℕ):rotSumG u A (t % 64)=rotSumG u A t:=by
  unfold rotSumG
  exact congrArg sumF (List.map_congr_left fun z _ ↦ by rw [Nat.add_mod_mod])
theorem rot_hi (s:List F) (A:ℕ→F) (t:ℕ) :
    rotSumG (uHi s) A t = ∑ i∈range 56,s.getD i 0 * A ((i + 8 + t) % 64):=by
  have h:=Finset.sum_range_add (fun z ↦ uHi s z * A ((z + t) % 64)) 8 56
  simp only [Nat.reduceAdd] at h
  have h0 : ∑ z∈range 8,uHi s z * A ((z + t) % 64)=0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [uHi,if_neg (by have:=Finset.mem_range.mp hz; omega),zero_mul]
  rw [rotSumG,sumF_map_range,h,h0,zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uHi,if_pos (by omega),show 8 + i - 8=i by omega,show 8 + i + t=i + 8 + t by omega]
theorem rot_lo (s:List F) (A:ℕ→F) (t:ℕ) :
    rotSumG (uLo s) A t = ∑ i∈range 8,s.getD (56 + i) 0 * A ((i + t) % 64):=by
  have h:=Finset.sum_range_add (fun z ↦ uLo s z * A ((z + t) % 64)) 8 56
  simp only [Nat.reduceAdd] at h
  have h0 : ∑ z∈range 56,uLo s (8 + z) * A ((8 + z + t) % 64)=0 :=
    Finset.sum_eq_zero fun z _ ↦ by rw [uLo,if_neg (by omega),zero_mul]
  rw [rotSumG,sumF_map_range,h,h0,add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [uLo,if_pos (Finset.mem_range.mp hi),Nat.add_comm i 56]
theorem rot_s (s:List F) (A:ℕ→F) (t:ℕ) :
    rotSumG (uS s) A t=rotSumG (uHi s) A ((t + 56) % 64) + rotSumG (uLo s) A ((t + 56) % 64):=by
  have h:=Finset.sum_range_add (fun z ↦ uS s z * A ((z + t) % 64)) 56 8
  simp only [Nat.reduceAdd] at h
  rw [rot_hi,rot_lo,rotSumG,sumF_map_range,h]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uS,show (i + 8 + (t + 56) % 64) % 64=(i + t) % 64 by omega]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uS,show (i + (t + 56) % 64) % 64=(56 + i + t) % 64 by omega]
theorem ld (A:ℕ→F) (B:List F) (u:ℕ→F) {l:ℕ} (hl:l < 25) :
    ∑ z∈range 64,u z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0 =
      laneFormF B (rotSumG u A) l:=by
  rw [← sumF_map_range]
  exact lane_dotG A u B hl
theorem sum_ite_lt (f:ℕ→F) {n m:ℕ} (h:n≤m) :
    ∑ o∈range m,(if o < n then f o else 0) = ∑ o∈range n,f o:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have h1 : ∑ o∈range n,(if o < n then f o else 0) = ∑ o∈range n,f o :=
    Finset.sum_congr rfl fun o ho ↦ if_pos (Finset.mem_range.mp ho)
  have h2 : ∑ x∈range k,(if n + x < n then f (n + x) else 0)=0 :=
    Finset.sum_eq_zero fun x _ ↦ if_neg (by omega)
  rw [Finset.sum_range_add,h1,h2,add_zero]
theorem sum_ite_off (a n:ℕ) (h:a + n≤64) (g:ℕ→F) :
    ∑ o∈range 64,(if a≤o∧o < a + n then g o else 0) = ∑ l∈range n,g (a + l):=by
  have hsplit:64=a + (64 - a):=by omega
  rw [hsplit,Finset.sum_range_add]
  have h0 : ∑ o∈range a,(if a≤o∧o < a + n then g o else 0)=0 :=
    Finset.sum_eq_zero fun o ho ↦ if_neg (by have:=Finset.mem_range.mp ho; omega)
  rw [h0,zero_add,← sum_ite_lt (fun l ↦ g (a + l)) (show n≤64 - a by omega)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx:x < n
  · rw [if_pos ⟨by omega,by omega⟩,if_pos hx]
  · rw [if_neg (by omega),if_neg hx]
theorem sum_range_two (f:ℕ→F) : ∑ m∈range 2,f m=f 0 + f 1:=by
  simp [Finset.sum_range_succ]
end
theorem shW_dot (w s:List E2) (o:ℕ) :
    ∑ z∈range 64,shW w o z * s.getD z 0 =
      ∑ z∈range 64,uHi s z * w.getD (64 * o + z) 0 +
        ∑ z∈range 64,uLo s z * w.getD (64 * (o + 1) + z) 0:=by
  have h1:=Finset.sum_range_add (fun z ↦ shW w o z * s.getD z 0) 56 8
  have h2:=Finset.sum_range_add (fun z ↦ uHi s z * w.getD (64 * o + z) 0) 8 56
  have h3:=Finset.sum_range_add (fun z ↦ uLo s z * w.getD (64 * (o + 1) + z) 0) 8 56
  simp only [Nat.reduceAdd] at h1 h2 h3
  have e1 : ∑ x∈range 8,uHi s x * w.getD (64 * o + x) 0=0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [uHi,if_neg (by have:=Finset.mem_range.mp hx; omega),zero_mul]
  have e2 : ∑ x∈range 56,uLo s (8 + x) * w.getD (64 * (o + 1) + (8 + x)) 0=0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [uLo,if_neg (by omega),zero_mul]
  rw [h1,h2,h3,e1,e2,zero_add,add_zero]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
  · rw [shW,if_pos (Finset.mem_range.mp hx),uHi,if_pos (by omega),show 8 + x - 8=x by omega,
      show 64 * o + x + 8=64 * o + (8 + x) by omega]
    ring
  · rw [shW,if_neg (by omega),uLo,if_pos (Finset.mem_range.mp hx),
      show 64 * (o + 1) + (56 + x) - 56=64 * (o + 1) + x by omega,show x + 56=56 + x by omega]
    ring
def XF (A:ℕ→E2) (B s:List E2) (o:ℕ):E2 :=
  laneFormF B (rotSumG (uHi s) A) o + laneFormF B (rotSumG (uLo s) A) (o + 1)
theorem eqAt_kernelN {ϱs:List E2} {n o:ℕ} (hϱ:ϱs.length=n) (ho:o < 2 ^ n) :
    Lvm.E2V.eqAtF ϱs o=(eqKernelF ϱs).getD o 0:=by
  rw [eqKernelF_getD,hϱ,if_pos ho]
theorem eqAt_kernel {ϱs:List E2} (hϱ:ϱs.length=6) {o:ℕ} (ho:o < 64) :
    Lvm.E2V.eqAtF ϱs o=(eqKernelF ϱs).getD o 0 :=
  eqAt_kernelN hϱ (lt_of_lt_of_eq ho (by norm_num))
theorem treeSum (A:ℕ→E2) (B:List E2) (rtop ϱtop:E2) (ϱs s:List E2)
    (hϱ:ϱs.length=3) :
    ∑ z∈range 64,treeWt rtop ϱtop (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      (1 + rtop) * (1 + ϱtop) * ∑ o∈range 8,(eqKernelF ϱs).getD o 0 * XF A B s o +
      rtop * ϱtop * ∑ o∈range 4,(eqKernelF ϱs).getD o 0 * XF A B s o:=by
  have hP : ∀ o < 8,∑ z∈range 64,pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
      XF A B s o:=by
    intro o ho
    have h : ∑ z∈range 64,pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
        ∑ z∈range 64,shW (linearTransposeF (prodWG A B)) o z * s.getD z 0 :=
      Finset.sum_congr rfl fun z _ ↦ by rw [pwP,if_pos ho]
    rw [h,shW_dot,ld A B (uHi s) (show o < 25 by omega),
      ld A B (uLo s) (show o + 1 < 25 by omega),XF]
  have hL : ∀ o,∑ z∈range 64,pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
      if o < 4 then XF A B s o else 0:=by
    intro o
    by_cases ho:o < 4
    · have h : ∑ z∈range 64,pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0 =
          ∑ z∈range 64,shW (linearTransposeF (prodWG A B)) o z * s.getD z 0 :=
        Finset.sum_congr rfl fun z _ ↦ by rw [pwL,if_pos ho]
      rw [if_pos ho,h,shW_dot,ld A B (uHi s) (show o < 25 by omega),
        ld A B (uLo s) (show o + 1 < 25 by omega),XF]
    · rw [if_neg ho]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [pwL,if_neg ho,zero_mul]
  have hsplit : ∀ z,treeWt rtop ϱtop (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ o∈range 8,(eqKernelF ϱs).getD o 0 *
        ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
          rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)):=by
    intro z
    rw [treeWt,Finset.sum_mul]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [eqAt_kernelN hϱ (lt_of_lt_of_eq (Finset.mem_range.mp ho) (by norm_num))]
    ring
  have hinner : ∀ o∈range 8,∑ z∈range 64,(eqKernelF ϱs).getD o 0 *
        ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
          rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)) =
      (1 + rtop) * (1 + ϱtop) * ((eqKernelF ϱs).getD o 0 * XF A B s o) +
        rtop * ϱtop * (if o < 4 then (eqKernelF ϱs).getD o 0 * XF A B s o else 0):=by
    intro o ho
    have ho':=Finset.mem_range.mp ho
    have hf : ∑ z∈range 64,(eqKernelF ϱs).getD o 0 *
          ((1 + rtop) * (1 + ϱtop) * (pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0) +
            rtop * ϱtop * (pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0)) =
        (eqKernelF ϱs).getD o 0 * ((1 + rtop) * (1 + ϱtop) *
            ∑ z∈range 64,pwP (linearTransposeF (prodWG A B)) o z * s.getD z 0 +
          rtop * ϱtop *
            ∑ z∈range 64,pwL (linearTransposeF (prodWG A B)) o z * s.getD z 0):=by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    rw [hf,hP o ho',hL o]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun z _ ↦ hsplit z,Finset.sum_comm,
    Finset.sum_congr rfl hinner,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_ite_lt (n:=4) (m:=8) _ (by norm_num)]
theorem spSumMulti (A:ℕ→E2) (B:List E2) (rseg ϱs s:List E2)
    (hr:rseg.length=3) (hϱ:ϱs.length=8) :
    ∑ z∈range 64,Lvm6.KB.spWtB rseg (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m∈range 8,(eqKernelF rseg).getD m 0 *
        ∑ l∈range 25,(eqKernelF ϱs).getD (25 * m + l) 0 *
          laneFormF B (rotSumG (uS s) A) l:=by
  have hz : ∀ z,Lvm6.KB.spWtB rseg (linearTransposeF (prodWG A B)) ϱs z * s.getD z 0 =
      ∑ m∈range 8,∑ l∈range 25,(eqKernelF rseg).getD m 0 *
        ((eqKernelF ϱs).getD (25 * m + l) 0 *
          (uS s z * (linearTransposeF (prodWG A B)).getD (64 * l + z) 0)):=by
    intro z
    rw [Lvm6.KB.spWtB,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm':=Finset.mem_range.mp hm
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl':=Finset.mem_range.mp hl
    rw [eqAt_kernelN hr (show m < 2 ^ 3 by omega),
      eqAt_kernelN hϱ (show 25 * m + l < 2 ^ 8 by omega),uS]
    ring
  rw [Finset.sum_congr rfl fun z _ ↦ hz z,Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl':=Finset.mem_range.mp hl
  rw [← Finset.mul_sum,← Finset.mul_sum,ld A B (uS s) hl']
end Lvm6.QK.En
end

-- Lvm6QKEnd.lean
section
set_option autoImplicit false
namespace Lvm6.QK.En
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)
open Finset
variable {c:Ctx} {M:Mem}
theorem ev2_of_zero {z:C2} (hz:z.val M=0):ev2 M z=0:=by simp [ev2,hz]
theorem ev2_getDz {z:C2} (hz:ev2 M z=0) (l:List C2) (i:ℕ) :
    ev2 M (l.getD i z)=(l.map (ev2 M)).getD i 0:=by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i]? <;> simp [hz]
theorem ev2_headDz {z:C2} (hz:ev2 M z=0) (l:List C2) :
    ev2 M (l.headD z)=(l.map (ev2 M)).headD 0:=by
  cases l <;> simp [hz]
theorem getD_range_map {β:Type} (f:ℕ→β) (d:β) {n i:ℕ} (h:i < n) :
    ((List.range n).map f).getD i d=f i:=by
  simp [List.getD_eq_getElem?_getD,h]
theorem ev2_dot_range (n:ℕ) (f g:ℕ→C2) :
    (((List.range n).map fun i ↦ (f i,g i)).map fun e ↦ ev2 M e.1 * ev2 M e.2).sum =
      ∑ i∈range n,ev2 M (f i) * ev2 M (g i):=by
  rw [List.map_map]
  exact lsum_range' _ n
theorem hsE_mul (a b d:C2):Hs c M (g2Mul a b d) fun r ↦ ev2 M r=ev2 M a * ev2 M b + ev2 M d :=
  hs_mono (hs_g2Mul a b d) fun _ h ↦ ev2_mul h
theorem hsE_add (a b:C2):Hs c M (g2Add a b) fun r ↦ ev2 M r=ev2 M a + ev2 M b :=
  hs_mono (hs_g2Add a b) fun _ h ↦ ev2_add h
theorem hsE_one (a:C2):Hs c M (g2One a) fun r ↦ ev2 M r=1 + ev2 M a :=
  hs_mono (hs_g2One a) fun _ h ↦ by simp [ev2,h,FE2.toE2_add,FE2.toE2_one]
theorem hsE_sum (s:C2) (cs:List C2) :
    Hs c M (g2Sum s cs) fun r ↦ ev2 M r=ev2 M s + (cs.map (ev2 M)).sum :=
  hs_mono (hs_g2Sum s cs) fun r h ↦ by
    rw [ev2,h,FE2.toE2_add,ev2_sum,List.map_map]
    rfl
theorem hsE_dot (acc:C2) (l:List (C2 × C2)) :
    Hs c M (g2Dot acc l) fun r ↦ ev2 M r=ev2 M acc + (l.map fun e ↦ ev2 M e.1 * ev2 M e.2).sum :=
  hs_mono (hs_g2Dot acc l) fun r h ↦ by
    have hm:(FE2.toE2 ∘ fun e:C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2:=by
      funext e; simp [ev2,FE2.fe2_mul_eq]
    rw [ev2,h,FE2.toE2_add,ev2_sum,List.map_map,hm]
    rfl
theorem hsE_mapB {α:Type} (f:α→BM C2) (g:α→E2) : ∀ (l:List α),
    (∀ a∈l,Hs c M (f a) fun r ↦ ev2 M r=g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M)=l.map g
  | [],_ => hs_pure rfl
  | a :: l,hf => hs_bind (hf a (by simp)) fun r hr ↦
      hs_bind (hsE_mapB f g l fun b hb ↦ hf b (by simp [hb])) fun rs hrs ↦
        hs_pure (by rw [List.map_cons,List.map_cons,hr,hrs])
theorem hsE_eqTab {z one:C2} (hz0:z.val M=0) (hone:one.val M=1) (pt:List C2) :
    Hs c M (g2EqTab z [one] pt) fun t ↦ t.map (ev2 M)=eqKernelF (pt.map (ev2 M)) :=
  hs_mono (hs_g2EqTab hz0 [one] pt) fun _ h ↦ eqTab_ev2 hone pt h
theorem chk_of_assert {m t f e:C2} (he:e.val M=m.val M * t.val M + f.val M)
    (hE:e.val M=0):ev2 M m * ev2 M t=ev2 M f:=by
  have h0:m.val M * t.val M=f.val M:=by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R:=FE2)
  simp only [ev2,← FE2.fe2_mul_eq,h0]
theorem chk_of_add_assert {t f e:C2} (he:e.val M=t.val M + f.val M)
    (hE:e.val M=0):ev2 M t=ev2 M f:=by
  have h0:t.val M=f.val M:=by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R:=FE2)
  simp only [ev2,h0]
theorem layEnd_repR' (g:ℕ) : ∀ (n a:ℕ),layEnd (rep n (rnd 2 g)) a=a + 14 * n
  | 0,a => rfl
  | n + 1,a => by
    rw [rep_succ,layEnd_append,layEnd_repR' g n]
    simp only [rnd,layEnd]; ring
def laneFormG (z:C2) (Bc:List C2) (Rf:ℕ→C2) (l:ℕ):BM C2 :=
  g2Dot z ((lanePairs l).map fun p ↦ (Bc.getD p.1 z,Rf p.2))
def laneWG (β:C2) (tb:List C2) (z:C2) (l:ℕ):BM C2 :=
  g2Mul β (tb.getD (Lvm.keccakAlong (64 * l) 3 / 64) z) (tb.getD (Lvm.keccakAlong (64 * l) 4 / 64) z) >>=
    fun t ↦ g2Mul β t (tb.getD l z)
def wDataG (z one:C2) (pos:List C2) (β:C2):BM (List C2 × List C2) :=
  g2EqTab z [one] (pos.take 6) >>= fun ta ↦ g2EqTab z [one] (pos.drop 6) >>= fun tb ↦
    mapB (laneWG β tb z) (List.range 25) >>= fun bc ↦ pure (ta,bc)
def entG (z:C2) (ta bc:List C2) (j:ℕ):BM C2 :=
  laneFormG z bc (fun k ↦ ta.getD ((j % 64 + k) % 64) z) (j / 64)
def cwG (z:C2) (ta bc:List C2) (bits:List ℕ):BM C2 :=
  mapB (entG z ta bc) bits >>= fun es ↦ g2Sum z es
def vG (κ:ℕ) (z:C2) (claim:ClaimC) (cwp cwl:C2):BM C2 :=
  g2Add cwp cwl >>= fun d ↦
  g2Mul (claim.point.getD (κ - 5) z) d cwp >>= fun inner ↦
  g2Sum z claim.mu >>= fun sm ↦
  g2Mul sm inner claim.value
def foldPairsG (r:C2):List C2→BM (List C2)
  | a :: b :: rest => g2Add b a >>= fun d ↦ g2Mul d r a >>= fun x ↦
    foldPairsG r rest >>= fun xs ↦ pure (x :: xs)
  | _ => pure []
def mleG:List C2→List C2→BM (List C2)
  | cur,[] => pure cur
  | cur,r :: rs => foldPairsG r cur >>= fun nx ↦ mleG nx rs
def rotTabsG (z:C2) (sl ta:List C2):BM (List C2 × List C2 × List C2) :=
  mapB (fun t ↦ g2Dot z ((List.range 56).map fun i ↦ (sl.getD i z,ta.getD ((i + 8 + t) % 64) z)))
    (List.range 64) >>= fun rh ↦
  mapB (fun t ↦ g2Dot z ((List.range 8).map fun i ↦ (sl.getD (56 + i) z,ta.getD ((i + t) % 64) z)))
    (List.range 64) >>= fun rl ↦
  mapB (fun t ↦ g2Add (rh.getD ((t + 56) % 64) z) (rl.getD ((t + 56) % 64) z)) (List.range 64) >>=
    fun rs ↦ pure (rh,rl,rs)
def treeTotG (z one:C2) (ta bc sl:List C2) (rtop:C2) (ϱ:List C2):BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] (ϱ.drop 1) >>= fun te ↦
  mapB (fun o ↦ laneFormG z bc (fun k ↦ R.1.getD (k % 64) z) o >>= fun a ↦
    laneFormG z bc (fun k ↦ R.2.1.getD (k % 64) z) (o + 1) >>= fun b ↦ g2Add a b)
    (List.range 8) >>= fun X ↦
  g2Dot z ((List.range 8).map fun o ↦ (te.getD o z,X.getD o z)) >>= fun T1 ↦
  g2Dot z ((List.range 4).map fun o ↦ (te.getD o z,X.getD o z)) >>= fun T2 ↦
  g2One rtop >>= fun rtop1 ↦ g2One (ϱ.getD 0 z) >>= fun ϱtop1 ↦
  g2Mul rtop1 ϱtop1 z >>= fun cP ↦
  g2Mul rtop (ϱ.getD 0 z) z >>= fun cL ↦
  g2Mul cP T1 z >>= fun a1 ↦ g2Mul cL T2 a1
def spTotMultiG (z one:C2) (ta bc sl rseg ϱ:List C2):BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] ϱ >>= fun te ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (laneFormG z bc fun k ↦ R.2.2.getD (k % 64) z) (List.range 25) >>= fun LS ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (te.getD (25 * m + l) z,LS.getD l z))) (List.range 8) >>= fun Sm ↦
  g2Dot z ((List.range 8).map fun m ↦ (segs.getD m z,Sm.getD m z))
def slC (R q:ℕ):List C2:=(List.range 64).map fun i ↦ ld2 (q + 14 * R + 2 * i)
theorem hs_laneFormG {z:C2} (hz:ev2 M z=0) (Bc:List C2) (Rf:ℕ→C2) (R:ℕ→E2)
    (hR : ∀ k,ev2 M (Rf k)=R k) (l:ℕ) :
    Hs c M (laneFormG z Bc Rf l) fun r ↦ ev2 M r=laneFormF (Bc.map (ev2 M)) R l :=
  hs_mono (hsE_dot _ _) fun r h ↦ by
    rw [h,hz,zero_add,laneForm_pairs,List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
      simp only [Function.comp_apply,ev2_getDz hz,hR])
theorem hs_wDataG {z one:C2} (hz0:z.val M=0) (hone:one.val M=1) (pos:List C2) (β:C2) :
    Hs c M (wDataG z one pos β) fun o ↦ o.1.map (ev2 M)=eqKernelF ((pos.map (ev2 M)).take 6) ∧
      o.2.map (ev2 M)=laneWB (pos.map (ev2 M)) (ev2 M β):=by
  have hz:=ev2_of_zero hz0
  unfold wDataG
  refine hs_bind (hsE_eqTab hz0 hone _) fun ta hta ↦ hs_bind (hsE_eqTab hz0 hone _) fun tb htb ↦
    hs_bind (hsE_mapB (laneWG β tb z) (fun l ↦ (eqKernelF ((pos.map (ev2 M)).drop 6)).getD l 0 +
      ev2 M β * ((eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 4 / 64) 0 +
        ev2 M β * (eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 3 / 64) 0))
      (List.range 25) fun l _ ↦ ?_) fun bc hbc ↦ hs_pure ⟨by rw [hta,List.map_take],hbc⟩
  rw [List.map_drop] at htb
  unfold laneWG
  refine hs_bind (hsE_mul _ _ _) fun t ht ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr,ht,ev2_getDz hz,htb]
  ring
theorem hs_cwG {z:C2} (hz:ev2 M z=0) (ta bc:List C2) (a B:List E2)
    (hta:ta.map (ev2 M)=eqKernelF a) (hbc:bc.map (ev2 M)=B) (bits:List ℕ)
    (hb : ∀ j∈bits,j < 1600) :
    Hs c M (cwG z ta bc bits) fun r ↦ ev2 M r=cW (linearTransposeF (prodWG (eqAtG a) B)) bits:=by
  unfold cwG
  refine hs_bind (hsE_mapB _ (fun j ↦ (linearTransposeF (prodWG (eqAtG a) B)).getD j 0) bits
      fun j hj ↦ hs_mono (hs_laneFormG hz bc _ (fun k ↦ eqAtG a ((j % 64 + k) % 64))
        (fun k ↦ by rw [ev2_getDz hz,hta]; rfl) (j / 64))
        fun r hr ↦ by rw [hr,hbc,lt_posF _ _ (hb j hj)])
    fun es hes ↦ hs_mono (hsE_sum z es) fun r hr ↦ ?_
  rw [hr,hz,zero_add,hes,cW]
theorem hs_vG (κ:ℕ) {z:C2} (hz:ev2 M z=0) (claim:ClaimC) (cl:KClaim E2)
    (hv:ev2 M claim.value=cl.value) (hmu:claim.mu.map (ev2 M)=cl.mu)
    (hpoint:claim.point.map (ev2 M)=cl.point) (cwp cwl:C2)
    (hp:ev2 M cwp=cW cl.weights cPbits) (hl:ev2 M cwl=cW cl.weights cLbits) :
    Hs c M (vG κ z claim cwp cwl) fun r ↦ ev2 M r=treeV' κ cl:=by
  unfold vG
  refine hs_bind (hsE_add _ _) fun d hd ↦
    hs_bind (hsE_mul _ _ _) fun inner hinner ↦
    hs_bind (hsE_sum _ _) fun sm hsm ↦
    hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr,hsm,hinner,hd,hp,hl,hv,ev2_getDz hz,hpoint,hmu,hz,zero_add,
    ← sumF_eq_sum,treeV']
  ring
theorem hs_foldPairsG (r:C2) : ∀ l:List C2,
    Hs c M (foldPairsG r l) fun o ↦ o.map (ev2 M)=foldPairsF (ev2 M r) (l.map (ev2 M))
  | [] => hs_pure rfl
  | [_] => hs_pure rfl
  | a :: b :: rest => hs_bind (hsE_add b a) fun d hd ↦ hs_bind (hsE_mul d r a) fun x hx ↦
      hs_bind (hs_foldPairsG r rest) fun xs hxs ↦ hs_pure (by
        rw [List.map_cons,hxs,hx,hd]
        exact congrArg₂ List.cons (by ring) rfl)
theorem hs_mleG : ∀ (cur pt:List C2),Hs c M (mleG cur pt) fun o ↦
    o.map (ev2 M)=(pt.map (ev2 M)).foldl (fun cur r ↦ foldPairsF r cur) (cur.map (ev2 M))
  | cur,[] => hs_pure rfl
  | cur,r :: rs => hs_bind (hs_foldPairsG r cur) fun nx hnx ↦ hs_mono (hs_mleG nx rs) fun o ho ↦ by
      rw [ho,hnx,List.map_cons,List.foldl_cons]
theorem hs_mle {z:C2} (hz:ev2 M z=0) (mu pt:List C2) :
    Hs c M (mleG mu pt) fun o ↦
      ev2 M (o.headD z)=multilinearEvalF (mu.map (ev2 M)) (pt.map (ev2 M)) :=
  hs_mono (hs_mleG mu pt) fun o ho ↦ by rw [ev2_headDz hz,ho,multilinearEvalF]
theorem hs_rotTabsG {z:C2} (hz:ev2 M z=0) (sl ta:List C2) (A:ℕ→E2)
    (hA : ∀ k,ev2 M (ta.getD k z)=A k) :
    Hs c M (rotTabsG z sl ta) fun R ↦
      R.1.map (ev2 M)=(List.range 64).map (rotSumG (uHi (sl.map (ev2 M))) A) ∧
      R.2.1.map (ev2 M)=(List.range 64).map (rotSumG (uLo (sl.map (ev2 M))) A) ∧
      R.2.2.map (ev2 M)=(List.range 64).map (rotSumG (uS (sl.map (ev2 M))) A):=by
  unfold rotTabsG
  refine hs_bind (hsE_mapB _ (rotSumG (uHi (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr,hz,zero_add,ev2_dot_range,rot_hi]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA,ev2_getDz hz]) fun rh hrh ↦
    hs_bind (hsE_mapB _ (rotSumG (uLo (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr,hz,zero_add,ev2_dot_range,rot_lo]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA,ev2_getDz hz]) fun rl hrl ↦
    hs_bind (hsE_mapB _ (rotSumG (uS (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_add _ _) fun r hr ↦ by
        rw [hr,rot_s,ev2_getDz hz,ev2_getDz hz,hrh,hrl,
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num:(64:ℕ) > 0)),
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num:(64:ℕ) > 0))]) fun rs hrs ↦
    hs_pure ⟨hrh,hrl,hrs⟩
theorem hs_treeTotG {z one:C2} (hz0:z.val M=0) (hone:one.val M=1) (ta bc sl:List C2)
    (a B:List E2) (hta:ta.map (ev2 M)=eqKernelF a) (hbc:bc.map (ev2 M)=B)
    (rtop:C2) (ϱ:List C2) (hϱ:ϱ.length=4) :
    Hs c M (treeTotG z one ta bc sl rtop ϱ) fun r ↦ ev2 M r =
      ∑ x∈range 64,treeWt (ev2 M rtop) ((ϱ.map (ev2 M)).getD 0 0)
        (linearTransposeF (prodWG (eqAtG a) B)) ((ϱ.map (ev2 M)).drop 1) x *
          (sl.map (ev2 M)).getD x 0:=by
  have hz:=ev2_of_zero hz0
  have hA : ∀ k,ev2 M (ta.getD k z)=eqAtG a k:=fun k ↦ by rw [ev2_getDz hz,hta]; rfl
  have hRf : ∀ (Rc:List C2) (u:ℕ→E2),
      Rc.map (ev2 M)=(List.range 64).map (rotSumG u (eqAtG a)) →
        ∀ k,ev2 M (Rc.getD (k % 64) z)=rotSumG u (eqAtG a) k:=fun Rc u h k ↦ by
    rw [ev2_getDz hz,h,getD_range_map _ _ (Nat.mod_lt k (by norm_num:(64:ℕ) > 0)),rotSum_mod']
  have hϱs:((ϱ.map (ev2 M)).drop 1).length=3:=by simp [hϱ]
  unfold treeTotG
  refine hs_bind (hs_rotTabsG hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨h1,h2,-⟩:=hR
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  rw [List.map_drop] at hte
  refine hs_bind (hsE_mapB _ (XF (eqAtG a) B (sl.map (ev2 M))) _ fun o _ ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h1) o) fun x hx ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h2) (o + 1)) fun y hy ↦
      hs_mono (hsE_add x y) fun r hr ↦ by rw [hr,hx,hy,hbc,XF]) fun X hX ↦ ?_
  refine hs_bind (hsE_dot _ _) fun T1 hT1 ↦ hs_bind (hsE_dot _ _) fun T2 hT2 ↦
    hs_bind (hsE_one _) fun rtop1 hrtop1 ↦ hs_bind (hsE_one _) fun ϱtop1 hϱtop1 ↦
    hs_bind (hsE_mul _ _ _) fun cP hcP ↦ hs_bind (hsE_mul _ _ _) fun cL hcL ↦
    hs_bind (hsE_mul _ _ _) fun a1 ha1 ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  have hT1':ev2 M T1 = ∑ o∈range 8,(eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o:=by
    rw [hT1,hz,zero_add,ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz,ev2_getDz hz,hte,hX,getD_range_map _ _ (Finset.mem_range.mp ho)]
  have hT2':ev2 M T2 = ∑ o∈range 4,(eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o:=by
    rw [hT2,hz,zero_add,ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz,ev2_getDz hz,hte,hX,
        getD_range_map _ _ (show o < 8 by have:=Finset.mem_range.mp ho; omega)]
  rw [treeSum _ _ _ _ _ _ hϱs]
  simp only [hr,ha1,hT1',hT2',hcL,hcP,hrtop1,hϱtop1,hz,ev2_getDz hz]
  ring
theorem slC_ev2 (R q:ℕ):(slC R q).map (ev2 M)=scal M (q + 14 * R) 64:=by
  rw [slC,scal,List.map_map]
  rfl
def treeEndCore (κ q:ℕ) (claim:ClaimC) (pos:List C2) (β:C2) (gate:Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  cwG z wd.1 wd.2 cPbits >>= fun cwp ↦ cwG z wd.1 wd.2 cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 8 q v' >>= fun lv ↦
  mleG claim.mu (lv.1.take 4) >>= fun ml ↦
  treeTotG z one wd.1 wd.2 (slC 8 q) (claim.point.getD (κ - 5) z) (lv.1.drop 4) >>= fun tot ↦
  g2Mul (ml.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1,lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [z],slC 8 q)
def treeEndG (κ q:ℕ) (claim:ClaimC) (gate:Cell):BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore κ q claim pos β gate
  | .first _ => pure ([],[],[])
theorem treeEndCore_har {κ:ℕ} (q:ℕ) (claim:ClaimC) (pos:List C2) (β:C2) (gate:Cell)
    (hg:gate.val M=1) (hw:claim.w = .lt pos β) (hpl:pos.length=11) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) :
    HsA c M (treeEndCore κ q claim pos β gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M)=en.ϱ∧o.2.1.map (ev2 M)=en.pt∧o.2.2.map (ev2 M)=en.s):=by
  obtain ⟨hv,hmu,hpoint,hwts⟩:=hrep
  rw [hw,wOf,batchW_eq (by rw [List.length_map,hpl])] at hwts
  unfold treeEndCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz:=ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0,add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta,hbc⟩:=hwd
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cPbits (by simp [cPbits])))
    fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cLbits (by simp [cLbits])))
    fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c:=c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv hlv ↦ ?_
  obtain ⟨hom,homs,-⟩:=hlv
  have hlen:lv.1.length=8:=by rw [homs,List.length_map,sc2Ans_length]
  have hlen4:(lv.1.drop 4).length=4:=by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone wd.1 wd.2 (slC 8 q) _ _ hta hbc _ (lv.1.drop 4) hlen4))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk:=chk_of_assert he hE
  rw [hml,List.map_take,hmu,htot,List.map_drop,List.drop_drop,ev2_getDz hz,hpoint,hwts,slC_ev2] at hchk
  have hgd4:((lv.1.map (ev2 M)).drop 4).getD 0 0=(lv.1.map (ev2 M)).getD 4 0:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
  rw [hgd4] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q=layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [treeEndItems,layItems_append,layEnd_repR',List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁:=[]) (l₂:=[]) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_,?_,?_⟩)
    hpw evs hev
  · rw [hlvv.1,hlvv.2,hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append,List.map_take,List.map_drop,List.map_cons,List.map_nil,hpoint,hlvv.1,hz]
  · exact (slC_ev2 8 q).trans hs.symm
theorem treeEnd_har:TreeEndHarStmt treeEndG:=by
  intro κ _ q claim gate c M hg _ hex cl hrep
  obtain ⟨pos,β,hw,hpl⟩:=hex
  have e:treeEndG κ q claim gate=treeEndCore κ q claim pos β gate:=by
    simp only [treeEndG,hw]
  rw [e]
  exact treeEndCore_har q claim pos β gate hg hw hpl cl hrep
theorem hs_spTotMultiG {z one:C2} (hz0:z.val M=0) (hone:one.val M=1) (ta bc sl:List C2)
    (a B:List E2) (hta:ta.map (ev2 M)=eqKernelF a) (hbc:bc.map (ev2 M)=B)
    (rseg ϱ:List C2) (hr:rseg.length=3) (hϱ:ϱ.length=8) :
    Hs c M (spTotMultiG z one ta bc sl rseg ϱ) fun r ↦ ev2 M r =
      ∑ x∈range 64,Lvm6.KB.spWtB (rseg.map (ev2 M)) (linearTransposeF (prodWG (eqAtG a) B))
        (ϱ.map (ev2 M)) x * (sl.map (ev2 M)).getD x 0:=by
  have hz:=ev2_of_zero hz0
  have hA : ∀ k,ev2 M (ta.getD k z)=eqAtG a k:=fun k ↦ by rw [ev2_getDz hz,hta]; rfl
  have hr':(rseg.map (ev2 M)).length=3:=by simp [hr]
  have hϱs:(ϱ.map (ev2 M)).length=8:=by simp [hϱ]
  unfold spTotMultiG
  refine hs_bind (hs_rotTabsG hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨-,-,h3⟩:=hR
  have hRs : ∀ k,ev2 M (R.2.2.getD (k % 64) z)=rotSumG (uS (sl.map (ev2 M))) (eqAtG a) k :=
    fun k ↦ by
      rw [ev2_getDz hz,h3,getD_range_map _ _ (Nat.mod_lt k (by norm_num:(64:ℕ) > 0)),
        rotSum_mod']
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  refine hs_bind (hsE_eqTab hz0 hone _) fun segs hsegs ↦ ?_
  refine hs_bind (hsE_mapB _ (laneFormF B (rotSumG (uS (sl.map (ev2 M))) (eqAtG a))) _ fun l _ ↦
      hs_mono (hs_laneFormG hz bc _ _ hRs l) fun r hr ↦ by rw [hr,hbc]) fun LS hLS ↦ ?_
  refine hs_bind (hsE_mapB _ (fun m ↦ ∑ l∈range 25,
      (eqKernelF (ϱ.map (ev2 M))).getD (25 * m + l) 0 *
        laneFormF B (rotSumG (uS (sl.map (ev2 M))) (eqAtG a)) l) _ fun m _ ↦
      hs_mono (hsE_dot _ _) fun r hr' ↦ by
        rw [hr',hz,zero_add,ev2_dot_range]
        exact Finset.sum_congr rfl fun l hl ↦ by
          rw [ev2_getDz hz,ev2_getDz hz,hte,hLS,getD_range_map _ _ (Finset.mem_range.mp hl)])
    fun Sm hSm ↦ hs_mono (hsE_dot _ _) fun r hr'' ↦ ?_
  rw [hr'',hz,zero_add,ev2_dot_range,spSumMulti _ _ _ _ _ hr' hϱs]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [ev2_getDz hz,ev2_getDz hz,hsegs,hSm,getD_range_map _ _ (Finset.mem_range.mp hm)]
def spEndMultiCore (h q:ℕ) (claim:ClaimC) (pos:List C2) (β:C2) (gate:Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  sc2 8 q claim.value >>= fun lv ↦
  spTotMultiG z one wd.1 wd.2 (slC 8 q) (claim.point.drop h) lv.1 >>= fun tot ↦
  g2Add tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1,claim.point.take h ++ lv.1,slC 8 q)
def spEndMultiG (h q:ℕ) (claim:ClaimC) (gate:Cell):BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => spEndMultiCore h q claim pos β gate
  | .first _ => pure ([],[],[])
theorem spEndMultiCore_har {h:ℕ} (_hh:5≤h) (q:ℕ) (claim:ClaimC) (pos:List C2) (β:C2)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=h + 3)
    (hw:claim.w = .lt pos β) (hpl:pos.length=11) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) :
    HsA c M (spEndMultiCore h q claim pos β gate) fun o ↦
      Runs M (layItems spEndItemsMulti q) (Lvm6.KB.spongeEnd6Multi h cl)
        (fun en ↦ o.1.map (ev2 M)=en.ϱ∧o.2.1.map (ev2 M)=en.pt∧o.2.2.map (ev2 M)=en.s):=by
  obtain ⟨hv,-,hpoint,hwts⟩:=hrep
  rw [hw,wOf,batchW_eq (by rw [List.length_map,hpl])] at hwts
  have hrseg:(claim.point.drop h).length=3:=by simp [hpt]
  unfold spEndMultiCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz:=ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0,add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta,hbc⟩:=hwd
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c:=c) 2 (by norm_num) 8 q claim.value)
    (hs_sc2 8 q claim.value))) fun lv hlv ↦ ?_
  obtain ⟨hom,homs,-⟩:=hlv
  have hlen:lv.1.length=8:=by rw [homs,List.length_map,sc2Ans_length]
  refine hsA_bind (hsA_of_hs (hs_spTotMultiG hz0 hone wd.1 wd.2 (slC 8 q) _ _ hta hbc _ lv.1
      hrseg hlen)) fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk:=chk_of_add_assert he hE
  rw [htot,List.map_drop,hpoint,hwts,slC_ev2] at hchk
  intro hpw evs hev
  rw [show layItems spEndItemsMulti q=layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [spEndItemsMulti,layItems_append,layEnd_repR',List.append_nil]] at hpw hev
  rw [hv] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁:=[]) (l₂:=[]) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_,?_,?_⟩)
    hpw evs hev
  · rw [hlvv.1,hlvv.2,hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append,List.map_take,hpoint,hlvv.1]
  · exact (slC_ev2 8 q).trans hs.symm
theorem spEndMulti_har:SpEndMultiHarStmt spEndMultiG:=by
  intro h hh q claim gate c M hg hpt hex cl hrep
  obtain ⟨pos,β,hw,hpl⟩:=hex
  have e:spEndMultiG h q claim gate=spEndMultiCore h q claim pos β gate:=by
    simp only [spEndMultiG,hw]
  rw [e]
  exact spEndMultiCore_har hh q claim pos β gate hg hpt hw hpl cl hrep
end Lvm6.QK.En
end

-- Lvm6QKLay.lean
section
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters (E2)
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)
variable {c:Ctx} {M:Mem}
abbrev lA (q:ℕ):ℕ:=layEnd [.E 47] q
abbrev lB (q:ℕ):ℕ:=layEnd [.G 6] (lA q)
abbrev lC (κ q:ℕ):ℕ:=layEnd (rep (κ - 4) (rnd 2 2)) (lB q)
abbrev lD (κ q:ℕ):ℕ:=layEnd (rep 11 (rnd 3 2)) (lC κ q)
abbrev lE (κ q:ℕ):ℕ:=layEnd [.E 3] (lD κ q)
theorem lay_layer (κ:ℕ):P18.layerTape κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])))):=by
  simp only [Lvm6.Shape.layerTape,List.append_assoc]
  rfl
/-- A `require` that holds reads nothing (its decision procedure taken from the program). -/
theorem runs_require' {c:Prop} {inst:Decidable c} (hc:c) :
    Runs M [] (@LeanVM.Protocol.Compile.VerifierProgram.require c inst) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(),by simp [LeanVM.Protocol.Compile.VerifierProgram.require,hc,
      LeanVM.Protocol.Compile.VerifierProgram.after],trivial⟩
theorem runs_layerTail (M:Mem) (cl:KClaim E2) (s:E2) (pt' lpv:List E2) (fin:E2) (r:ℕ)
    (hB:dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF s) * ev2 M (ld2 r) + (sumF (instWeightsF s) + ev2 M (ld2 (r + 2))) *
        ev2 M (ld2 (r + 4)))=fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (layerTailE2N cl s pt' (lpv,fin))
      (fun cl' ↦ cl'=⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))),instWeightsF s,pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩):=by
  have e:scal M r 3=[ev2 M (ld2 r),ev2 M (ld2 (r + 2)),ev2 M (ld2 (r + 4))]:=by
    simp [scal,List.range_succ]
  unfold layerTailE2N
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht,e]
  refine runs_bind' (l₁:=[]) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂:=[]) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl
theorem runs_layer6 (M:Mem) (κ step q:ℕ) (cl:KClaim E2)
    (hA:projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu=cl.value)
    (v1:E2) (pt':List E2)
    (hpack:Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1=v1∧res.2=pt'))
    (lpv:List E2) (fin:E2)
    (hsc:Runs M (layItems (rep 11 (rnd 3 2)) (lC κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 11 none))
      (fun res ↦ res.1=lpv∧res.2=fin))
    (hB:dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4)))=fin) :
    Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) * (ev2 M (ld2 (lD κ q + 2)) +
        ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4))),instWeightsF (ev2 M (ld2 (lA q + 1))),
        pt',linearTransposeF (batchWF lpv (ev2 M (ld2 (lE κ q + 1))))⟩):=by
  rw [lay_layer]
  simp only [layItems_append]
  unfold layer6
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod ↦ ?_
  subst hprod
  refine runs_bind' (l₁:=[]) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1,hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl:lv=(lpv,fin):=Prod.ext hlv.1 hlv.2
  exact runs_layerTail M cl (ev2 M (ld2 (lA q + 1))) pt' lpv fin (lD κ q) hB
theorem runs_layer6K (M:Mem) (κ step q:ℕ) (cl:KClaim E2)
    (hA:projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu=cl.value)
    (v1:E2) (pt':List E2)
    (hpack:Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1=v1∧res.2=pt'))
    (lpv:List E2) (fin:E2)
    (hsc:Runs M (layItems (rep 11 (rnd 3 2)) (lC κ q)) (sumcheckVacE2 gC3 v1 4 8 3)
      (fun res ↦ res.1=lpv∧res.2=fin))
    (hB:dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4)))=fin) :
    Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) * (ev2 M (ld2 (lD κ q + 2)) +
        ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4))),instWeightsF (ev2 M (ld2 (lA q + 1))),
        pt',linearTransposeF (batchWF lpv (ev2 M (ld2 (lE κ q + 1))))⟩):=by
  rw [lay_layer]
  simp only [layItems_append]
  unfold layer6K
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod ↦ ?_
  subst hprod
  refine runs_bind' (l₁:=[]) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1,hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl:lv=(lpv,fin):=Prod.ext hlv.1 hlv.2
  exact runs_layerTail M cl (ev2 M (ld2 (lA q + 1))) pt' lpv fin (lD κ q) hB
theorem hs_eqRounds6_len : ∀ (q:ℕ) (value:C2) (rs:List C2),
    Hs c M (eqRounds6 q value rs) fun o ↦ o.2.length=rs.length
  | _,_,[] => hs_pure rfl
  | q,value,r :: rs => hs_bind (hs_eqRound6 q value r) fun rc _ ↦
    hs_bind (hs_eqRounds6_len (q + 14) rc.2 rs) fun res hres ↦ hs_pure (by simp [hres])
theorem hs_sc4_len : ∀ (R q:ℕ) (claim:C2),Hs c M (sc4 R q claim) fun o ↦ o.1.length=R
  | 0,_,_ => hs_pure rfl
  | R + 1,q,claim => hs_bind (hs_sc4Round q claim) fun rc _ ↦
    hs_bind (hs_sc4_len R (q + 16) rc.2) fun res hres ↦ hs_pure (by simp [hres])
def sc4VacRound (q:ℕ) (z claim:C2):BM (C2 × C2) :=
  let c2:=ld2 (q + 2)
  let c3:=ld2 (q + 4)
  g2Add claim c2 >>= fun s ↦ g2Add s c3 >>= fun c1 ↦ g2Mul c3 z c2 >>= fun t ↦
    g2Mul t z c1 >>= fun t' ↦ g2Mul t' z claim >>= fun nc ↦ pure (z,nc)
def sc4Vac (z:C2):ℕ→ℕ→C2→BM (List C2 × C2)
  | 0,_,claim => pure ([],claim)
  | R + 1,q,claim => sc4VacRound q z claim >>= fun rc ↦ sc4Vac z R (q + 16) rc.2 >>= fun res ↦
    pure (rc.1 :: res.1,res.2)
def sc4K (z:C2) (k m q:ℕ) (claim:C2):BM (List C2 × C2) :=
  sc4 k q claim >>= fun la ↦ sc4Vac z m (q + 16 * k) la.2 >>= fun lb ↦ pure (la.1 ++ lb.1,lb.2)
theorem rep_addK (k m:ℕ) (l:List Lvm6.Item):rep (k + m) l=rep k l ++ rep m l:=by
  simp only [rep,List.replicate_add,List.flatten_append]
theorem layEnd_rep3K (g:ℕ) : ∀ (n a:ℕ),layEnd (rep n (rnd 3 g)) a=a + 16 * n
  | 0,a => rfl
  | n + 1,a => by
    rw [rep_succ,layEnd_append,layEnd_rep3K g n]
    simp only [rnd,layEnd]; ring
theorem hs_sc4VacRound {z:C2} (hz:z.val M=0) (q:ℕ) (claim:C2) :
    Hs c M (sc4VacRound q z claim) (fun rc ↦ rc.1=z∧ev2 M rc.2=ev2 M claim) :=
  hs_bind (hs_g2Add _ _) fun _ _ ↦ hs_bind (hs_g2Add _ _) fun _ _ ↦
    hs_bind (hs_g2Mul _ _ _) fun _ _ ↦ hs_bind (hs_g2Mul _ _ _) fun _ _ ↦
      hs_bind (hs_g2Mul _ _ _) fun _ hnc ↦ hs_pure ⟨rfl,by
        rw [ev2_mul hnc,ev2_zero hz,mul_zero,zero_add]⟩
theorem hs_sc4Vac_pt {z:C2} (hz:z.val M=0) : ∀ (R q:ℕ) (claim:C2),
    Hs c M (sc4Vac z R q claim) fun o ↦ o.1=List.replicate R z
  | 0,_,_ => hs_pure rfl
  | R + 1,q,claim => hs_bind (hs_sc4VacRound hz q claim) fun rc hrc ↦
      hs_bind (hs_sc4Vac_pt hz R (q + 16) rc.2) fun res hres ↦ hs_pure (by
        show rc.1 :: res.1=z :: List.replicate R z
        rw [hrc.1,hres])
theorem sc4Vac_runs (g:ℕ) (hg:g≤64) {z:C2} (hz:z.val M=0) : ∀ (R q:ℕ) (claim:C2),
    Hs c M (sc4Vac z R q claim) fun o ↦
      Runs M (layItems (rep R (rnd 3 g)) q) (vacRoundsE2 g (ev2 M claim) 4 R)
        (fun res ↦ res.1=o.1.map (ev2 M)∧res.2=ev2 M o.2)
  | 0,_,_ => hs_pure (runs_pure ⟨rfl,rfl⟩)
  | R + 1,q,claim => by
    refine hs_bind (hs_sc4VacRound hz q claim) fun rc ⟨h1,h2⟩ ↦
      hs_bind (sc4Vac_runs g hg hz R (q + 16) rc.2) fun res hres ↦ hs_pure ?_
    rw [lay_rnd3']
    rw [h2] at hres
    have e:vacRoundsE2 g (ev2 M claim) 4 (R + 1) =
        ((roundPolyE2 4 (ev2 M claim) none >>= fun msg ↦ e2Sample g >>= fun ch ↦ pure (msg,ch)) >>=
          fun _ ↦ vacRoundsE2 g (ev2 M claim) 4 R >>= fun r ↦ pure ((0:E2) :: r.1,r.2)):=by
      simp only [vacRoundsE2,bind_assoc,pure_bind]
    rw [e]
    refine runs_bind' (l₂:=layItems (rep R (rnd 3 g)) (q + 16)) rfl (runs_plain4 g hg q _) fun _ _ ↦ ?_
    refine runs_bind' (l₂:=[]) (List.append_nil _).symm hres fun r hr ↦ runs_pure ?_
    show (0:E2) :: r.1=(rc.1 :: res.1).map (ev2 M)∧r.2=ev2 M res.2
    rw [hr.1,hr.2,h1,List.map_cons,ev2_zero hz]
    exact ⟨rfl,rfl⟩
theorem sc4K_runs (g:ℕ) (hg:g≤64) {z:C2} (hz:z.val M=0) (k m q:ℕ) (claim:C2) :
    Hs c M (sc4K z k m q claim) fun o ↦
      Runs M (layItems (rep (k + m) (rnd 3 g)) q) (sumcheckVacE2 g (ev2 M claim) 4 k m)
        (fun res ↦ res.1=o.1.map (ev2 M)∧res.2=ev2 M o.2)∧o.1.length=k + m:=by
  unfold sc4K
  refine hs_bind (hs_and (sc4_runs g hg k q claim) (hs_sc4_len k q claim)) fun la ⟨hla,hlal⟩ ↦
    hs_bind (hs_and (sc4Vac_runs g hg hz m (q + 16 * k) la.2) (hs_sc4Vac_pt hz m _ la.2))
      fun lb ⟨hlb,hlbp⟩ ↦ hs_pure ⟨?_,?_⟩
  · rw [rep_addK,layItems_append,layEnd_rep3K]
    unfold sumcheckVacE2
    refine runs_bind hla fun a ha ↦ ?_
    rw [ha.2]
    refine runs_bind' (l₂:=[]) (List.append_nil _).symm hlb fun b hb ↦ runs_pure ⟨?_,hb.2⟩
    show a.1 ++ b.1=(la.1 ++ lb.1).map (ev2 M)
    rw [ha.1,hb.1,List.map_append]
  · show (la.1 ++ lb.1).length=k + m
    rw [List.length_append,hlal,hlbp,List.length_replicate]
def layBody (κ step q:ℕ) (claim:ClaimC) (gate:Cell) (z one:C2) (fs:List C2)
    (dotG:List C2→BM C2):BM ClaimC :=
  let prodC:=(List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s:=ld2 (lA q + 1)
  let t0:=ld2 (lD κ q)
  let t1:=ld2 (lD κ q + 2)
  let t2:=ld2 (lD κ q + 4)
  let β:=ld2 (lE κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 11 (lC κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v',mu',vp.2,.lt lc.1 β⟩
def layBodyK (κ step q:ℕ) (claim:ClaimC) (gate:Cell) (z one:C2) (fs:List C2)
    (dotG:List C2→BM C2):BM ClaimC :=
  let prodC:=(List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s:=ld2 (lA q + 1)
  let t0:=ld2 (lD κ q)
  let t1:=ld2 (lD κ q + 2)
  let t2:=ld2 (lD κ q + 4)
  let β:=ld2 (lE κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4K z 8 3 (lC κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v',mu',vp.2,.lt lc.1 β⟩
abbrev LtS (w:WRep):Prop := ∃ pos β,w = .lt pos β∧pos.length=11
theorem layBody_har (κ:ℕ) (step:ℕ) (hstep:step < 24) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ - 4) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) {z one:C2} (hz:z.val M=0) (hone:one.val M=1) (fs:List C2)
    (hfs:fs.map (ev2 M)=(List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG:List C2→BM C2)
    (hdot : ∀ lp:List C2,lp.length=11→Hs c M (dotG lp) fun d ↦
      ev2 M d=dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBody κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w):=by
  obtain ⟨hv,hmu,hpt',-⟩:=hrep
  have hz':=ev2_zero hz
  have hprod:((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M)=scal M q 47:=by
    rw [List.map_map]
    rfl
  unfold layBody
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA:projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu=cl.value:=by
    have h0:e1.val M=claim.value.val M:=by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R:=FE2)
    have h1:ev2 M e1=ev2 M claim.value:=by simp only [ev2,h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt',List.length_map,hpt]),← hproj,← hiota,
      ← hv,sumF_eq_sum,← hmu,← h1,he1,hsm,hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c:=c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp,hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c:=c) gC3 (by norm_num) 11 (lC κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lc ⟨hlc,hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun kt0 hkt0 ↦
    hsA_bind (hsA_of_hs (hs2_add _ _)) fun k1 hk1 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB:dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4)))=ev2 M lc.2:=by
    have h0:dot.val M * m.val M=lc.2.val M:=by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R:=FE2)
    have h1:ev2 M dot * ev2 M m=ev2 M lc.2:=by simp only [ev2,← FE2.fe2_mul_eq,h0]
    rw [← h1,hdt,hm,hk1,hkt0,hkap,hz',hmu',sumF_eq_sum]
    ring
  rw [hpt,hpt',hv0,hprod] at hvp
  refine runs_mono (runs_layer6 M κ step q cl hA _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_,hmu',rfl,rfl⟩,by show vp.2.length=κ - 4; rw [hvpl,hpt],lc.1,_,rfl,hlcl⟩
  show ev2 M v'=ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) *
    (ev2 M (ld2 (lD κ q + 2)) + ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4)))
  rw [hv',htt]
  ring
theorem layBodyK_har (κ:ℕ) (step:ℕ) (hstep:step < 24) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ - 4) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) {z one:C2} (hz:z.val M=0) (hone:one.val M=1) (fs:List C2)
    (hfs:fs.map (ev2 M)=(List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG:List C2→BM C2)
    (hdot : ∀ lp:List C2,lp.length=11→Hs c M (dotG lp) fun d ↦
      ev2 M d=dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyK κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w):=by
  obtain ⟨hv,hmu,hpt',-⟩:=hrep
  have hz':=ev2_zero hz
  have hprod:((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M)=scal M q 47:=by
    rw [List.map_map]
    rfl
  unfold layBodyK
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA:projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu=cl.value:=by
    have h0:e1.val M=claim.value.val M:=by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R:=FE2)
    have h1:ev2 M e1=ev2 M claim.value:=by simp only [ev2,h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt',List.length_map,hpt]),← hproj,← hiota,
      ← hv,sumF_eq_sum,← hmu,← h1,he1,hsm,hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c:=c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp,hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (sc4K_runs (c:=c) gC3 (by norm_num) hz 8 3 (lC κ q) vp.1))
    fun lc ⟨hlc,hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun kt0 hkt0 ↦
    hsA_bind (hsA_of_hs (hs2_add _ _)) fun k1 hk1 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB:dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4)))=ev2 M lc.2:=by
    have h0:dot.val M * m.val M=lc.2.val M:=by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R:=FE2)
    have h1:ev2 M dot * ev2 M m=ev2 M lc.2:=by simp only [ev2,← FE2.fe2_mul_eq,h0]
    rw [← h1,hdt,hm,hk1,hkt0,hkap,hz',hmu',sumF_eq_sum]
    ring
  rw [hpt,hpt',hv0,hprod] at hvp
  refine runs_mono (runs_layer6K M κ step q cl hA _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_,hmu',rfl,rfl⟩,by show vp.2.length=κ - 4; rw [hvpl,hpt],lc.1,_,rfl,hlcl⟩
  show ev2 M v'=ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) *
    (ev2 M (ld2 (lD κ q + 2)) + ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4)))
  rw [hv',htt]
  ring
def layW (κ step q:ℕ) (claim:ClaimC) (gate:Cell) (z one:C2):WRep→BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyK κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length=11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBody κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate
def layer6G (κ step q:ℕ) (claim:ClaimC) (gate:Cell):BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layW κ step q claim gate z one claim.w
theorem layer6G_har' (κ:ℕ) (_hκ:5≤κ) (step:ℕ) (hstep:step < 24) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ - 4) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) (hlt:LtS claim.w) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w):=by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz,add_zero] at hone
  have hw:=hrep.2.2.2
  cases hcw:claim.w with
  | first rl =>
    obtain ⟨_,_,hl,_⟩:=hlt
    rw [hcw] at hl
    exact WRep.noConfusion hl
  | lt pos β =>
    simp only [hcw,wOf] at hw
    simp only [layW]
    split_ifs with hl
    · have hW:cl.weights=linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))):=by
        rw [← hw,batchW_eq (p:=pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBody_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
        hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
      · rw [hfs,hW,List.map_take]
      · rw [hd,hW,List.map_take]
    · exact hsA_failG hone hg
theorem layer6G_harF (κ:ℕ) (step:ℕ) (hstep:step < 24) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ - 4) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) (rl:List C2) (hfirst:claim.w = .first rl) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6K κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w):=by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz,add_zero] at hone
  have hw:=hrep.2.2.2
  simp only [hfirst,wOf] at hw
  simp only [hfirst,layW]
  refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
    hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
  refine layBodyK_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
    hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
  · rw [hfs,← hw,firstW_eq]
  · rw [hd,← hw,firstW_eq]
def laysG (κ:ℕ):List ℕ→ℕ→ClaimC→Cell→BM ClaimC
  | [],_,claim,_ => pure claim
  | step :: steps,q,claim,gate =>
    layer6G κ step q claim gate >>= fun o ↦ laysG κ steps (layEnd (P18.layerTape κ) q) o gate
def layers6G (κ q:ℕ) (claim:ClaimC) (gate:Cell):BM ClaimC:=laysG κ (List.range 24) q claim gate
theorem laysG_runs (κ:ℕ) (hκ:5≤κ) : ∀ (steps:List ℕ) (q:ℕ) (claim:ClaimC) (gate:Cell),
    (∀ s∈steps,s < 24)→gate.val M=1→claim.point.length=κ - 4 →
      ∀ cl:KClaim E2,ClaimRep M claim cl→LtS claim.w →
        HsA c M (laysG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (P18.layerTape κ)) q) (layers6 κ steps cl)
            (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧(LtS claim.w∨steps≠[]→LtS o.w))
  | [],_,_,_,_,_,hpt,_,hrep,_ =>
    hsA_pure (runs_pure ⟨hrep,hpt,fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps,q,claim,gate,hs,hg,hpt,cl,hrep,hlt => by
    simp only [laysG]
    refine hsA_bind (layer6G_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep hlt) fun o ho ↦ ?_
    have hrest:HsA c M (laysG κ steps (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
        ∀ cl',(ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w) →
          Runs M (layItems (rep steps.length (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
            (layers6 κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl''∧o2.point.length=κ - 4 ∧
              (LtS claim.w∨step :: steps≠[]→LtS o2.w)):=by
      intro p hh ha cl' ⟨h1,h2,h3⟩
      exact runs_mono (laysG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg h2
        cl' h1 h3 p hh ha) fun _ ⟨r1,r2,r3⟩ ↦ ⟨r1,r2,fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons,rep_succ,layItems_append]
    simp only [layers6]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'
theorem layers6G_runs (κ:ℕ) (hκ:5≤κ) (q:ℕ) (claim:ClaimC) (gate:Cell) (hg:gate.val M=1)
    (hpt:claim.point.length=κ - 4) (cl:KClaim E2) (hrep:ClaimRep M claim cl) (rl:List C2)
    (hfirst:claim.w = .first rl) :
    HsA c M (layers6G κ q claim gate) fun o ↦
      Runs M (layItems (rep 24 (P18.layerTape κ)) q)
        (layer6K κ 0 cl >>= fun c0 ↦ layers6 κ (List.range' 1 23) c0)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w):=by
  have hr:List.range 24=0 :: List.range' 1 23:=by decide
  unfold layers6G
  rw [hr]
  simp only [laysG]
  refine hsA_bind (layer6G_harF κ 0 (by norm_num) q claim gate hg hpt cl hrep rl hfirst) fun o ho ↦ ?_
  have hrest:HsA c M (laysG κ (List.range' 1 23) (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
      ∀ cl',(ClaimRep M o cl'∧o.point.length=κ - 4∧LtS o.w) →
        Runs M (layItems (rep 23 (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
          (layers6 κ (List.range' 1 23) cl')
          (fun cl'' ↦ ClaimRep M o2 cl''∧o2.point.length=κ - 4∧LtS o2.w):=by
    intro p hh ha cl' ⟨h1,h2,h3⟩
    have hs : ∀ s∈List.range' 1 23,s < 24:=fun s hs' ↦ by
      rw [List.mem_range'] at hs'; omega
    exact runs_mono (laysG_runs κ hκ (List.range' 1 23) _ o gate hs hg h2 cl' h1 h3 p hh ha)
      fun _ ⟨r1,r2,r3⟩ ↦ ⟨r1,r2,r3 (Or.inl h3)⟩
  refine hsA_mono hrest fun o2 h2 ↦ ?_
  rw [show (24:ℕ)=23 + 1 from rfl,rep_succ,layItems_append]
  exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'
abbrev lCB (κ q:ℕ):ℕ:=layEnd (rep (κ + 3) (rnd 2 2)) q
abbrev lDB (κ q:ℕ):ℕ:=layEnd (rep 11 (rnd 3 2)) (lCB κ q)
abbrev lEB (κ q:ℕ):ℕ:=layEnd [.E 3] (lDB κ q)
theorem runs_layerTailB (M:Mem) (cl:KClaim E2) (pt' lpv:List E2) (fin:E2) (r:ℕ)
    (hB:dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 r) + (1 + ev2 M (ld2 (r + 2))) * ev2 M (ld2 (r + 4)))=fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (Lvm6.KB.layerTailB cl pt' (lpv,fin))
      (fun cl' ↦ cl'=⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))),[],pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩):=by
  have e:scal M r 3=[ev2 M (ld2 r),ev2 M (ld2 (r + 2)),ev2 M (ld2 (r + 4))]:=by
    simp [scal,List.range_succ]
  unfold Lvm6.KB.layerTailB
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht,e]
  refine runs_bind' (l₁:=[]) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂:=[]) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl
theorem runs_layer6Multi (M:Mem) (κ step q:ℕ) (cl:KClaim E2)
    (v1:E2) (pt':List E2)
    (hpack:Runs M (layItems (rep (κ + 3) (rnd 2 2)) q)
      (packRoundsN gC3 cl.point (cl.value + Lvm6.KB.iotaSB κ step cl))
      (fun res ↦ res.1=v1∧res.2=pt'))
    (lpv:List E2) (fin:E2)
    (hsc:Runs M (layItems (rep 11 (rnd 3 2)) (lCB κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 11 none))
      (fun res ↦ res.1=lpv∧res.2=fin))
    (hB:dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDB κ q)) + (1 + ev2 M (ld2 (lDB κ q + 2))) * ev2 M (ld2 (lDB κ q + 4)))=fin) :
    Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lDB κ q)) + ev2 M (ld2 (lEB κ q + 1)) * (ev2 M (ld2 (lDB κ q + 2)) +
        ev2 M (ld2 (lEB κ q + 1)) * ev2 M (ld2 (lDB κ q + 4))),[],
        pt',linearTransposeF (batchWF lpv (ev2 M (ld2 (lEB κ q + 1))))⟩):=by
  rw [Lvm6.KB.layerItemsB_eq]
  simp only [layItems_append]
  unfold Lvm6.KB.layer6Multi
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1,hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl:lv=(lpv,fin):=Prod.ext hlv.1 hlv.2
  exact runs_layerTailB M cl pt' lpv fin (lDB κ q) hB
def layBodyMulti (κ step q:ℕ) (claim:ClaimC) (gate:Cell) (z one:C2) (fs:List C2)
    (dotG:List C2→BM C2):BM ClaimC :=
  let t0:=ld2 (lDB κ q)
  let t1:=ld2 (lDB κ q + 2)
  let t2:=ld2 (lDB κ q + 4)
  let β:=ld2 (lEB κ q + 1)
  iotaMultiG z one κ step claim.point fs >>= fun iota ↦
  g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  sc4 11 (lCB κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v',[],vp.2,.lt lc.1 β⟩
theorem layBodyMulti_har (κ:ℕ) (step:ℕ) (hstep:step < 3) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ + 3) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) {z one:C2} (hz:z.val M=0) (hone:one.val M=1) (fs:List C2)
    (hfs:fs.map (ev2 M)=(List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG:List C2→BM C2)
    (hdot : ∀ lp:List C2,lp.length=11→Hs c M (dotG lp) fun d ↦
      ev2 M d=dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBodyMulti κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ + 3∧LtS o.w):=by
  obtain ⟨hv,-,hpt',-⟩:=hrep
  unfold layBodyMulti
  refine hsA_bind (hsA_of_hs (hs_iotaMultiG hz hone κ step hstep claim.point fs cl hpt' hfs))
    fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_add _ _)) fun v0 hv0 ↦ ?_
  have hv0':ev2 M v0=cl.value + Lvm6.KB.iotaSB κ step cl:=by
    rw [hv0,hv,hiota]
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c:=c) gC3 (by norm_num) q v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp,hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c:=c) gC3 (by norm_num) 11 (lCB κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lc ⟨hlc,hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_one _)) fun t1' ht1' ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦ hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦ hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB:dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 (lDB κ q)) + (1 + ev2 M (ld2 (lDB κ q + 2))) * ev2 M (ld2 (lDB κ q + 4)))=ev2 M lc.2:=by
    have h0:dot.val M * m.val M=lc.2.val M:=by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R:=FE2)
    have h1:ev2 M dot * ev2 M m=ev2 M lc.2:=by simp only [ev2,← FE2.fe2_mul_eq,h0]
    rw [← h1,hdt,hm,ht1']
    ring
  rw [hpt,hpt',hv0'] at hvp
  refine runs_mono (runs_layer6Multi M κ step q cl _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_,rfl,rfl,rfl⟩,by show vp.2.length=κ + 3; rw [hvpl,hpt],lc.1,_,rfl,hlcl⟩
  show ev2 M v'=ev2 M (ld2 (lDB κ q)) + ev2 M (ld2 (lEB κ q + 1)) *
    (ev2 M (ld2 (lDB κ q + 2)) + ev2 M (ld2 (lEB κ q + 1)) * ev2 M (ld2 (lDB κ q + 4)))
  rw [hv',htt]
  ring
def layWMulti (κ step q:ℕ) (claim:ClaimC) (gate:Cell) (z one:C2):WRep→BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyMulti κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length=11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyMulti κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate
def layer6MultiG (κ step q:ℕ) (claim:ClaimC) (gate:Cell):BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWMulti κ step q claim gate z one claim.w
theorem layer6MultiG_har' (κ:ℕ) (_hκ:5≤κ) (step:ℕ) (hstep:step < 3) (q:ℕ) (claim:ClaimC)
    (gate:Cell) (hg:gate.val M=1) (hpt:claim.point.length=κ + 3) (cl:KClaim E2)
    (hrep:ClaimRep M claim cl) :
    HsA c M (layer6MultiG κ step q claim gate) fun o ↦
      Runs M (layItems (Lvm6.KB.layerItemsB κ) q) (Lvm6.KB.layer6Multi κ step cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ + 3∧LtS o.w):=by
  unfold layer6MultiG
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz,add_zero] at hone
  have hw:=hrep.2.2.2
  cases hcw:claim.w with
  | first rl =>
    simp only [hcw,wOf] at hw
    simp only [layWMulti]
    refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
      hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
    refine layBodyMulti_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
      hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
    · rw [hfs,← hw,firstW_eq]
    · rw [hd,← hw,firstW_eq]
  | lt pos β =>
    simp only [hcw,wOf] at hw
    simp only [layWMulti]
    split_ifs with hl
    · have hW:cl.weights=linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))):=by
        rw [← hw,batchW_eq (p:=pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBodyMulti_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
        hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
      · rw [hfs,hW,List.map_take]
      · rw [hd,hW,List.map_take]
    · exact hsA_failG hone hg
theorem layer6MultiG_har:LayerMultiHarStmt layer6MultiG :=
  fun κ hκ step hstep q claim gate _ _ hg hpt cl hrep ↦
    hsA_mono (layer6MultiG_har' κ hκ step hstep q claim gate hg hpt cl hrep) fun _ h ↦
      runs_mono h fun _ ⟨h1,h2,pos,β,h3,_⟩ ↦ ⟨h1,h2,pos,β,h3⟩
def laysMultiG (κ:ℕ):List ℕ→ℕ→ClaimC→Cell→BM ClaimC
  | [],_,claim,_ => pure claim
  | step :: steps,q,claim,gate =>
    layer6MultiG κ step q claim gate >>= fun o ↦
      laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate
def layers6MultiG (κ q:ℕ) (claim:ClaimC) (gate:Cell):BM ClaimC :=
  laysMultiG κ (List.range 3) q claim gate
theorem laysMultiG_runs (κ:ℕ) (hκ:5≤κ) : ∀ (steps:List ℕ) (q:ℕ) (claim:ClaimC) (gate:Cell),
    (∀ s∈steps,s < 3)→gate.val M=1→claim.point.length=κ + 3 →
      ∀ cl:KClaim E2,ClaimRep M claim cl →
        HsA c M (laysMultiG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) q)
            (Lvm6.KB.layers6Multi κ steps cl)
            (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ + 3∧(LtS claim.w∨steps≠[]→LtS o.w))
  | [],_,_,_,_,_,hpt,_,hrep =>
    hsA_pure (runs_pure ⟨hrep,hpt,fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps,q,claim,gate,hs,hg,hpt,cl,hrep => by
    simp only [laysMultiG]
    refine hsA_bind (layer6MultiG_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep)
      fun o ho ↦ ?_
    have hrest:HsA c M (laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate) fun o2 ↦
        ∀ cl',(ClaimRep M o cl'∧o.point.length=κ + 3∧LtS o.w) →
          Runs M (layItems (rep steps.length (Lvm6.KB.layerItemsB κ)) (layEnd (Lvm6.KB.layerItemsB κ) q))
            (Lvm6.KB.layers6Multi κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl''∧o2.point.length=κ + 3 ∧
              (LtS claim.w∨step :: steps≠[]→LtS o2.w)):=by
      intro p hh ha cl' ⟨h1,h2,h3⟩
      exact runs_mono (laysMultiG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs'))
        hg h2 cl' h1 p hh ha) fun _ ⟨r1,r2,r3⟩ ↦ ⟨r1,r2,fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons,rep_succ,layItems_append]
    simp only [Lvm6.KB.layers6Multi]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'
theorem layers6MultiG_runs (κ:ℕ) (hκ:5≤κ) (q:ℕ) (claim:ClaimC) (gate:Cell) (hg:gate.val M=1)
    (hpt:claim.point.length=κ + 3) (cl:KClaim E2) (hrep:ClaimRep M claim cl) :
    HsA c M (layers6MultiG κ q claim gate) fun o ↦
      Runs M (layItems (rep 3 (Lvm6.KB.layerItemsB κ)) q)
        (Lvm6.KB.layers6Multi κ (List.range 3) cl)
        (fun cl' ↦ ClaimRep M o cl'∧o.point.length=κ + 3∧LtS o.w) :=
  hsA_mono (laysMultiG_runs κ hκ (List.range 3) q claim gate (fun _ hs ↦ List.mem_range.mp hs) hg hpt cl hrep)
    fun _ h ↦ runs_mono h fun _ ⟨h1,h2,h3⟩ ↦ ⟨h1,h2,h3 (Or.inr (by simp))⟩
end Lvm6.QK
end

-- Lvm6QKTree.lean
section
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c:Ctx} {M:Mem}
theorem runs_and {β:Type} {lay:List LEv} {p:VerifierProgram β} {P Q:β→Prop}
    (hP:Runs M lay p P) (hQ:Runs M lay p Q):Runs M lay p fun b ↦ P b∧Q b:=fun hp evs he ↦ by
  obtain ⟨o1,h1,hP1⟩:=hP hp evs he
  obtain ⟨o2,h2,hQ2⟩:=hQ hp evs he
  rw [h1] at h2
  cases h2
  exact ⟨o1,h1,hP1,hQ2⟩
theorem hsA_forall {α ι:Type} {g:BM α} {R:ι→Prop} {Q:ι→α→Prop}
    (h : ∀ i,R i→HsA c M g (Q i)):HsA c M g fun o ↦ ∀ i,R i→Q i o :=
  fun p hh ha i hi ↦ h i hi p hh ha
theorem ev2_headD_of {l:List C2} {L:List E2} (h:l.map (ev2 M)=L) (hl:0 < L.length) :
    ev2 M (l.headD default)=L.headD 0:=by
  cases l with
  | nil => subst h; simp at hl
  | cons x xs => subst h; rfl
theorem treeItems_split (κ:ℕ) :
    treeItems κ=headItems κ ++ (rep 24 (P18.layerTape κ) ++ treeEndItems):=by
  simp only [treeItems,Shape.treePart,↓reduceIte,Shape.keccakCoreTape,headItems,
    treeEndItems,List.cons_append,List.nil_append,List.append_assoc,
    show κ - 1 - 1=κ - 2 by omega]
  rfl
def claim0 (value:C2) (mu inst rlane:List C2):ClaimC:=⟨value,mu,inst.drop 4,.first rlane⟩
theorem claim0_rep (value:C2) (mu inst rlane:List C2) (out:List E2)
    (hmu:mu.map (ev2 M)=(firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).mu)
    (hv:ev2 M value=(firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).value) :
    ClaimRep M (claim0 value mu inst rlane)
      (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out):=by
  simp only [ClaimRep,claim0,wOf,List.map_drop]
  exact ⟨hv,hmu,rfl,by rw [firstClaimT]⟩
def treeG6 (κ a:ℕ) (gate:Cell):BM TreeOutC :=
  let q1:=layEnd (headItems κ) a
  let q2:=layEnd (rep 24 (P18.layerTape κ)) q1
  treeHeadG κ a >>= fun hd ↦
  layers6G κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate >>= fun cl ↦
  En.treeEndG κ q2 cl gate >>= fun en ↦
  pure ⟨hd.δ,hd.ρ,hd.dd,hd.u,en.2.1,en.2.2⟩
theorem treeHar:TreeHarStmt treeG6:=by
  refine fun κ hκ a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [treeItems_split κ,layItems_append,layItems_append,treeProg_head]
  unfold treeG6
  refine hsA_bind (hsA_of_hs (treeHead_runs (c:=c) (M:=M) κ a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R:=fun v ↦ HeadRep M hd v∧v=headVals M κ a) fun v hv ↦ ?_)
    fun o h ↦ runs_bind (runs_and hhd (runs_treeHead M κ a)) h
  obtain ⟨⟨hδ,hρ,hdd,hu,ho,hrl,hlan,hmu,hval⟩,hvv⟩:=hv
  have hρl:v.2.1.length=κ - 1:=by rw [hvv]; simp [headVals,draws]; omega
  have hrep0:=claim0_rep (M:=M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
    (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
    (by rw [hmu,List.map_cons,hu,hρ,hrl]) (by rw [hval,List.map_cons,hu,hρ,hrl])
  rw [List.map_cons,hu,hρ,hrl] at hrep0
  have hpt0:(claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length=κ - 4:=by
    have h1:=congrArg List.length hρ
    simp only [List.length_map] at h1
    simp only [claim0,List.length_drop,List.length_cons]
    omega
  unfold treeRest
  refine hsA_bind (layers6G_runs κ hκ _ _ gate hg hpt0 _ hrep0 _ rfl) fun cl hcl ↦ ?_
  refine hsA_bind (hsA_forall (R:=fun cl' ↦ ClaimRep M cl cl'∧cl.point.length=κ - 4∧LtS cl.w)
    fun cl' h ↦ En.treeEnd_har κ hκ _ cl gate c M hg h.2.1 h.2.2 cl' h.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hδ,hρ,hdd,hu,he.2.1,he.2.2⟩
theorem spItemsMulti_split (h:ℕ) :
    Lvm6.KB.spItemsB h =
      spHeadItemsMulti h ++ (rep 3 (Lvm6.KB.layerItemsB h) ++ (midItemsMulti ++ spEndItemsMulti)):=by
  simp only [Lvm6.KB.spItemsB,Lvm6.KB.coreItemsB,Lvm6.KB.headCoreItemsB,spHeadItemsMulti,
    midItemsMulti,spEndItemsMulti,List.cons_append,List.nil_append,List.append_assoc]
theorem spRestMulti_eq (h:ℕ) (x:SpHeadV):spRestMulti h x =
    Lvm6.KB.layers6Multi h (List.range 3)
      (Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.1 x.2.2.2) >>= fun claim ↦
    midProgMulti (x.2.2.1.take 3) (x.2.2.1.drop 3) x.2.2.2 >>= fun r ↦
    Lvm6.KB.spongeEnd6Multi h claim >>= fun en ↦
    pure (x.1,x.2.1,(⟨x.2.2.1,x.2.2.2,claim,r.1,r.2⟩,en)):=by
  simp only [spRestMulti,midProgMulti,bind_assoc,pure_bind]
def claim0Multi (value:C2) (mu inst sl:List C2):ClaimC :=
  ⟨value,mu,inst ++ sl.take 3,.first (sl.drop 3)⟩
theorem claim0Multi_rep (value:C2) (mu inst sl:List C2) (cst:E2) (out:List E2)
    (hmu:mu.map (ev2 M)=(Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3)
      ((sl.map (ev2 M)).drop 3) out cst).mu)
    (hv:ev2 M value=(Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3)
      ((sl.map (ev2 M)).drop 3) out cst).value) :
    ClaimRep M (claim0Multi value mu inst sl)
      (Lvm6.KB.firstClaimB (inst.map (ev2 M)) ((sl.map (ev2 M)).take 3) ((sl.map (ev2 M)).drop 3) out cst) :=
  ⟨hv,hmu,by simp [claim0Multi,Lvm6.KB.firstClaimB,List.map_take],by
    simp [claim0Multi,wOf,Lvm6.KB.firstClaimB]⟩
def spG6Multi (h a:ℕ) (gate:Cell):BM SpOutC :=
  let q1:=layEnd (spHeadItemsMulti h) a
  let q2:=layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  spHeadGMulti h a >>= fun hd ↦
  layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate >>= fun cl ↦
  spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate >>= fun om ↦
  En.spEndMultiG h (layEnd midItemsMulti q2) cl gate >>= fun en ↦
  pure ⟨hd.r,hd.v,om.1,om.2,en.2.1,en.2.2⟩
theorem spHarMulti:SpHarMultiStmt spG6Multi:=by
  refine fun h hh a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [spItemsMulti_split h,layItems_append,layItems_append,layItems_append,spCaller6Multi_head]
  unfold spG6Multi
  refine hsA_bind (hsA_of_hs (spHeadMulti_runs (c:=c) (M:=M) h a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R:=fun x ↦ SpHeadRepMulti M hd x∧x=spHeadValsMulti M h a) fun x hx ↦ ?_)
    fun o hp ↦ runs_bind (runs_and hhd (runs_spHeadMulti M h a)) hp
  obtain ⟨⟨hr,hv,hsl,hcst,hlan,hmu,hval⟩,hxx⟩:=hx
  have hsl8:x.2.2.1.length=8:=by rw [hxx]; simp [spHeadValsMulti,draws]
  have hrl:x.1.length=h:=by rw [hxx]; simp [spHeadValsMulti,gdraws]
  have hrep0:=claim0Multi_rep (M:=M) hd.value hd.mu hd.r hd.sl x.2.2.2 x.2.1
    (by rw [hmu,hr,hsl]) (by rw [hval,hr,hsl])
  rw [hr,hsl] at hrep0
  have hpt0:(claim0Multi hd.value hd.mu hd.r hd.sl).point.length=h + 3:=by
    have h1:=congrArg List.length hr
    have h2:=congrArg List.length hsl
    simp only [List.length_map] at h1 h2
    simp only [claim0Multi,List.length_append,List.length_take]
    omega
  rw [spRestMulti_eq h]
  refine hsA_bind (layers6MultiG_runs h hh _ _ gate hg hpt0 _ hrep0) fun cl hcl ↦ ?_
  have hmid:=spMidMulti_har (c:=c) (M:=M)
    (layEnd (rep 3 (Lvm6.KB.layerItemsB h)) (layEnd (spHeadItemsMulti h) a))
    hd.cst (hd.sl.take 3) hd.lanes (x.2.2.1.take 3) (x.2.2.1.drop 3)
    (by simp [hsl8]) (by rw [List.map_take,hsl]) (by simp [hsl8]) hlan gate hg
  rw [hcst] at hmid
  refine hsA_bind hmid fun om hom ↦ ?_
  refine hsA_bind (hsA_forall (R:=fun cl' ↦ ClaimRep M cl cl'∧cl.point.length=h + 3∧LtS cl.w)
    fun cl' hc ↦ En.spEndMulti_har h hh _ cl gate c M hg hc.2.1 hc.2.2 cl' hc.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦ runs_bind hom fun r hr' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hr,hv,hr'.1.symm,hr'.2.symm,he.2.1,he.2.2⟩
end Lvm6.QK
end
