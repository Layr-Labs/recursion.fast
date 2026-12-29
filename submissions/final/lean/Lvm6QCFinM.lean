import Lvm6QCFinB
import Lvm6SpProg
import Lvm6TyStmt
import Lvm6QDWire

-- Lvm6QCFinC.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK
variable {c:Ctx} {M:Mem}
theorem eqPt_nil (y:List E2):eqPt [] y=1:=by simp [eqPt]
theorem eqPt_nil' (a:List E2):eqPt a []=1:=by simp [eqPt]
theorem eqPt_cons (a b:E2) (x y:List E2):eqPt (a :: x) (b :: y)=(1 + a + b) * eqPt x y:=by
  unfold eqPt
  rw [List.zipWith_cons_cons,List.prod_cons]
  linear_combination (a * b * (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) x y).prod) * two_E2
theorem eqPt_comm : ∀ (a b:List E2),eqPt a b=eqPt b a
  | [],_ => by simp [eqPt_nil,eqPt_nil']
  | _ :: _,[] => by simp [eqPt_nil,eqPt_nil']
  | a0 :: a,b0 :: b => by rw [eqPt_cons,eqPt_cons,eqPt_comm a b]; ring
theorem eqPt_append : ∀ (a b x:List E2),
    eqPt (a ++ b) x=eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [],b,x => by simp [eqPt_nil]
  | _ :: _,_,[] => by simp [eqPt_nil']
  | a0 :: a,b,x0 :: x => by
    rw [List.cons_append,eqPt_cons,eqPt_append a b x,List.length_cons,List.take_succ_cons,
      List.drop_succ_cons,eqPt_cons,mul_assoc]
theorem eqPt_bitsF : ∀ (y:List E2) (w n:ℕ),
    eqPt y (E2V.bitsF w n)=E2V.eqAtF (y.take n) w
  | [],_,_ => by simp [eqPt_nil]
  | _ :: _,_,0 => by simp [E2V.bitsF,eqPt_nil']
  | y0 :: y,w,n + 1 => by
    rw [E2V.bitsF,eqPt_cons,eqPt_bitsF y (w / 2) n,List.take_succ_cons,E2V.eqAtF]
    split_ifs
    · linear_combination (E2V.eqAtF (y.take n) (w / 2)) * two_E2
    · ring
theorem eqEvalF_eq_eqPt : ∀ (a b:List E2),E2V.eqEvalF a b=eqPt a b
  | [],_ => by simp [E2V.eqEvalF,eqPt_nil]
  | _ :: _,[] => by simp [E2V.eqEvalF,eqPt_nil']
  | a0 :: a,b0 :: b => by rw [E2V.eqEvalF_cons,eqPt_cons,eqEvalF_eq_eqPt a b]
theorem eqAtF_aligned {m t i:ℕ} (ht:t % 2 ^ m=0) (hi:i < 2 ^ m) (X:List E2) :
    E2V.eqAtF X (t + i)=E2V.eqAtF (X.take m) i * E2V.eqAtF (X.drop m) (t / 2 ^ m):=by
  rcases le_or_gt m X.length with h | h
  · exact QD.eqAtF_block X ht hi h
  · rw [List.drop_eq_nil_of_le h.le,List.take_of_length_le h.le,
      show E2V.eqAtF ([]:List E2) (t / 2 ^ m)=1 from rfl,mul_one]
    obtain ⟨k,hk⟩:=(Nat.pow_dvd_pow 2 h.le).trans (Nat.dvd_of_mod_eq_zero ht)
    rw [E2V.eqAtF_mod X (t + i),E2V.eqAtF_mod X i,hk,Nat.add_comm,Nat.add_mul_mod_self_left]
theorem sum_eqAtF_mul_le : ∀ (ρ Y:List E2),Y.length≤ρ.length →
    ∑ i∈Finset.range (2 ^ ρ.length),E2V.eqAtF ρ i * E2V.eqAtF Y i=E2V.eqEvalF ρ Y
  | [],[],_ => by simp [E2V.eqEvalF,E2V.eqAtF]
  | [],_ :: _,h => by simp at h
  | a :: ρ,[],_ => by
    have h0 : ∀ n,E2V.eqAtF ([]:List E2) n=1:=fun _ ↦ rfl
    rw [List.length_cons,E2V.sum_cube_succW,
      show E2V.eqEvalF (a :: ρ) ([]:List E2)=E2V.eqEvalF ρ [] by simp [E2V.eqEvalF],
      ← sum_eqAtF_mul_le ρ [] (Nat.zero_le _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even,E2V.eqAtF_odd]
    simp only [h0]
    linear_combination (a * E2V.eqAtF ρ w) * two_E2
  | a :: ρ,b :: Y,h => by
    simp only [List.length_cons,add_le_add_iff_right] at h
    rw [List.length_cons,E2V.sum_cube_succW,E2V.eqEvalF_cons,← sum_eqAtF_mul_le ρ Y h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even,E2V.eqAtF_even,E2V.eqAtF_odd,E2V.eqAtF_odd]
    linear_combination (a * b * (E2V.eqAtF ρ w * E2V.eqAtF Y w)) * two_E2
def bitC (z one:C2):ℕ→ℕ→List C2
  | _,0 => []
  | w,n + 1 => (if w % 2=1 then one else z) :: bitC z one (w / 2) n
theorem bitC_map {z one:C2} (hz:ev2 M z=0) (hone:ev2 M one=1) :
    ∀ w n,(bitC z one w n).map (ev2 M)=(E2V.bitsF w n:List E2)
  | _,0 => rfl
  | w,n + 1 => by
    rw [bitC,List.map_cons,bitC_map hz hone (w / 2) n,E2V.bitsF]
    split_ifs <;> simp [hz,hone]
def eqAtG (z one:C2) (ys:List C2) (w:ℕ):BM C2:=eqPtG z one ys (bitC z one w ys.length)
theorem hs_eqAtG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) (ys:List C2) (w:ℕ) :
    Hs c M (eqAtG z one ys w) fun r ↦ ev2 M r=E2V.eqAtF (ys.map (ev2 M)) w :=
  hs_mono (hs_eqPtG hz hone ys _) fun r hr ↦ by
    rw [hr,bitC_map (ev2_of_zero hz) hone,eqPt_bitsF,List.take_of_length_le (by simp)]
theorem hs_eqClaimG (a x:List C2) (gate:Cell) :
    Hs c M (eqClaimG a x gate) fun r ↦ ev2 M r=eqPt (a.map (ev2 M)) (x.map (ev2 M)) :=
  hs_bind (hs_g2Zero _) fun _ hz ↦ hs_bind (hs_g2Const 1 _) fun one hone ↦
    hs_eqPtG hz (ev2_one' hone) a x
theorem ClaimAt.congr {Pre:Mem→Prop} {cl cl':Ring.Claim} {G:List C2→Cell→BM C2}
    (h:ClaimAt Pre cl G) (he : ∀ X,cl.1 X=cl'.1 X):ClaimAt Pre cl' G :=
  fun c M hP x gate hg ↦ hsA_mono (h c M hP x gate hg) fun o ho ↦ by rw [ho,he]
theorem oodClaim_ok (Pre:Mem→Prop) (zc:List C2) (z:List E2) (y:E2)
    (h : ∀ M,Pre M→zc.map (ev2 M)=z):ClaimAt Pre ((fun pt ↦ eqPt z pt),y) (eqClaimG zc) :=
  eqClaim_ok Pre zc z y h
def eqBitsClaimG (a:List C2) (w n:ℕ) (x:List C2) (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one (a ++ bitC z one w n) x
theorem eqBitsClaim_ok (Pre:Mem→Prop) (a:List C2) (al:List E2) (w n:ℕ) (v:E2)
    (ha : ∀ M,Pre M→a.map (ev2 M)=al) :
    ClaimAt Pre ((fun pt ↦ eqPt (al ++ E2V.bitsF w n) pt),v) (eqBitsClaimG a w n):=by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) _ x) fun r hr ↦ ?_)
  rw [hr,List.map_append,ha M hP,bitC_map (ev2_of_zero hz) (ev2_one' hone)]
theorem cOut_ok (Pre:Mem→Prop) (o:K.SpOut) (rc:List C2)
    (h : ∀ M,Pre M→ rc.map (ev2 M)=o.1 ++ o.2.2.1.ϱm) :
    ClaimAt Pre (SP.cOut o) (eqBitsClaimG rc 2 2) :=
  eqBitsClaim_ok Pre rc _ 2 2 _ h
theorem cTied_ok (Pre:Mem→Prop) (o:K.SpOut) (l:ℕ) (rc:List C2)
    (h : ∀ M,Pre M→ rc.map (ev2 M)=o.1) :
    ClaimAt Pre (SP.cTied o l) (eqBitsClaimG rc (736 + l) 10) :=
  eqBitsClaim_ok Pre rc _ (736 + l) 10 _ h
def aboveG (p:LeanVM.Protocol.Verifier.Placement) (G:List C2→Cell→BM C2) (x:List C2)
    (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one (x.drop p.variableCount) (p.index / 2 ^ p.variableCount) >>= fun s ↦
      G (x.take p.variableCount) gate >>= fun i ↦ g2Mul s i z
theorem hsA_aboveG (p:LeanVM.Protocol.Verifier.Placement) {G:List C2→Cell→BM C2}
    {w:List E2→E2} (x:List C2) {gate:Cell}
    (hG:HsA c M (G (x.take p.variableCount) gate) fun o ↦
      ev2 M o=w ((x.take p.variableCount).map (ev2 M))) :
    HsA c M (aboveG p G x gate) fun o ↦
      ev2 M o=Mb.eqAboveG p (x.map (ev2 M)) * w ((x.map (ev2 M)).take p.variableCount):=by
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2Const 1 z))
    fun one hone ↦ hsA_bind (hsA_of_hs (hs_eqAtG hz (ev2_one' hone) _ _)) fun s hs ↦
      hsA_bind hG fun i hi ↦ hsA_of_hs (hs_mono (hs_g2Mul s i z) fun o ho ↦ ?_)
  obtain ⟨vc,idx⟩:=p
  rw [ev2_mul ho,ev2_of_zero hz,add_zero,hs,hi,Mb.eqAboveG_eq,List.map_drop,List.map_take]
theorem claimAt_above {Pre:Mem→Prop} (p:LeanVM.Protocol.Verifier.Placement)
    {w:List E2→E2} {v v':E2} {G:List C2→Cell→BM C2} (hG:ClaimAt Pre (w,v) G) :
    ClaimAt Pre ((fun X ↦ Mb.eqAboveG p X * w (X.take p.variableCount)),v') (aboveG p G) :=
  fun c M hP x gate hg ↦ hsA_aboveG p x (hG c M hP _ gate hg)
theorem regTerm_eq (r X:List E2) {lg b t:ℕ} (w:ℕ→ℕ) (hb:b % 2 ^ lg=0)
    (ht:t % 2 ^ lg=0) (hw : ∀ i < 2 ^ lg,w (b + i)=t + i) (hr:lg≤r.length) :
    ((List.range (2 ^ lg)).map fun i ↦ E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i))).sum =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        E2V.eqEvalF (r.take lg) (X.take lg):=by
  have hl:(r.take lg).length=lg:=by simp [hr]
  have hs:=sum_eqAtF_mul_le (r.take lg) (X.take lg) (by rw [hl]; exact List.length_take_le _ _)
  rw [hl] at hs
  rw [lsum_range]
  have key : ∀ i∈Finset.range (2 ^ lg),E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i)) =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        (E2V.eqAtF (r.take lg) i * E2V.eqAtF (X.take lg) i):=by
    intro i hi
    have hi':=Finset.mem_range.mp hi
    rw [hw i hi',eqAtF_aligned hb hi',eqAtF_aligned ht hi']
    ring
  rw [Finset.sum_congr rfl key,← Finset.mul_sum,hs]
def RegAff (Ti:Ty.TInst6) (s:Lvm.Typed.YSrc) (w:ℕ→ℕ)
    (regs:List (Lvm.Typed.YReg × ℕ)):Prop :=
  (Ti.lay.yregs.filter fun r ↦ r.src == s)=regs.map Prod.fst ∧
    ∀ p∈regs,p.1.base % 2 ^ p.1.log=0∧p.2 % 2 ^ p.1.log=0 ∧
      ∀ i < 2 ^ p.1.log,w (p.1.base + i)=p.2 + i
noncomputable def regT (r X:List E2) (q:ℕ × ℕ × ℕ):E2 :=
  E2V.eqAtF (r.drop q.1) (q.2.1 / 2 ^ q.1) * E2V.eqAtF (X.drop q.1) (q.2.2 / 2 ^ q.1) *
    E2V.eqEvalF (r.take q.1) (X.take q.1)
def regQs (regs:List (Lvm.Typed.YReg × ℕ)):List (ℕ × ℕ × ℕ) :=
  regs.map fun p ↦ (p.1.log,p.1.base,p.2)
theorem regClaimE_eq {Ti:Ty.TInst6} {s:Lvm.Typed.YSrc} {w:ℕ→ℕ}
    {regs:List (Lvm.Typed.YReg × ℕ)} (hA:RegAff Ti s w regs) {r:List E2}
    (hr : ∀ p∈regs,p.1.log≤r.length) (v:E2) (X:List E2) :
    (Ty.regClaimE Ti s w r v).1 X=((regQs regs).map (regT r X)).sum:=by
  obtain ⟨hf,ha⟩:=hA
  show Ty.regSumT Ti (fun s' ↦ s' == s) (fun y ↦ E2V.eqAtF X (w y)) r=_
  unfold Ty.regSumT
  rw [QD.regSumW_filter,hf,List.map_map,regQs,List.map_map]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨hb,ht,hw⟩:=ha p hp
  exact regTerm_eq r X w hb ht hw (hr p hp)
def regionG (z one acc:C2) (rc:List C2) (q:ℕ × ℕ × ℕ) (x:List C2):BM C2 :=
  eqAtG z one (rc.drop q.1) (q.2.1 / 2 ^ q.1) >>= fun s1 ↦
    eqAtG z one (x.drop q.1) (q.2.2 / 2 ^ q.1) >>= fun s2 ↦
      eqPtG z one (rc.take q.1) (x.take q.1) >>= fun s3 ↦ g2Mul s1 s2 z >>= fun u ↦ g2Mul u s3 acc
def regsG (z one:C2) (rc:List C2):C2→List (ℕ × ℕ × ℕ)→List C2→BM C2
  | acc,[],_ => pure acc
  | acc,q :: qs,x => regionG z one acc rc q x >>= fun a ↦ regsG z one rc a qs x
theorem hs_regsG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) (rc x:List C2) :
    ∀ (qs:List (ℕ × ℕ × ℕ)) (acc:C2),Hs c M (regsG z one rc acc qs x) fun o ↦
      ev2 M o=ev2 M acc + (qs.map (regT (rc.map (ev2 M)) (x.map (ev2 M)))).sum
  | [],acc => hs_pure (by simp)
  | q :: qs,acc => by
    refine hs_bind (hs_bind (hs_eqAtG hz hone _ _) fun s1 h1 ↦ hs_bind (hs_eqAtG hz hone _ _)
      fun s2 h2 ↦ hs_bind (hs_eqPtG hz hone _ _) fun s3 h3 ↦ hs_bind (hs_g2Mul s1 s2 z) fun u hu ↦
        hs_mono (hs_g2Mul u s3 acc) fun a ha ↦ (?_:ev2 M a=ev2 M acc +
          regT (rc.map (ev2 M)) (x.map (ev2 M)) q)) fun a ha ↦
      hs_mono (hs_regsG hz hone rc x qs a) fun o ho ↦ ?_
    · rw [ev2_mul ha,ev2_mul hu,ev2_of_zero hz,add_zero,h1,h2,h3,regT,
        ← eqEvalF_eq_eqPt,List.map_drop,List.map_drop,List.map_take,List.map_take]
      ring
    · rw [ho,ha,List.map_cons,List.sum_cons,add_assoc]
def regClaimG (rc:List C2) (qs:List (ℕ × ℕ × ℕ)) (x:List C2) (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ regsG z one rc z qs x
theorem regClaim_ok (Pre:Mem→Prop) (Ti:Ty.TInst6) (s:Lvm.Typed.YSrc) (w:ℕ→ℕ)
    (regs:List (Lvm.Typed.YReg × ℕ)) (hA:RegAff Ti s w regs) (rc:List C2) (ry:List E2)
    (v:E2) (hr : ∀ p∈regs,p.1.log≤ry.length) (h : ∀ M,Pre M→ rc.map (ev2 M)=ry) :
    ClaimAt Pre (Ty.regClaimE Ti s w ry v) (regClaimG rc (regQs regs)):=by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_regsG hz (ev2_one' hone) rc x _ z) fun o ho ↦ ?_)
  rw [ho,ev2_of_zero hz,zero_add,regClaimE_eq hA hr,h M hP]
def sflatClaimG (rc:List C2) (bs:ℕ):List C2→Cell→BM C2 :=
  aboveG ⟨16,Ty.recOff⟩ (regClaimG rc [(Ty.relayRounds,bs,0)])
def sflatClaimGG (r off sl:ℕ) (rc:List C2) (bs:ℕ):List C2→Cell→BM C2 :=
  aboveG ⟨r,off⟩ (regClaimG rc [(sl,bs,0)])
theorem sflatClaimG_eq_G:sflatClaimG=sflatClaimGG 16 Ty.recOff Ty.relayRounds:=rfl
theorem sflatClaim_okG (r off sl:ℕ) (Pre:Mem→Prop) (Ti:Ty.TInst6)
    (hok:Ti.Ok) (bs:ℕ)
    (hf:(Ti.lay.yregs.filter fun r ↦ r.src == .sflat)=[⟨bs,sl,.sflat⟩])
    (hw : ∀ p < 2 ^ sl,Ti.sflatW (bs + p)=p) (rc:List C2) (ry:List E2)
    (v:E2) (hry:sl≤ry.length) (h : ∀ M,Pre M→ rc.map (ev2 M)=ry) :
    ClaimAt Pre (Ty.recClaimG r off (Ty.regClaimE Ti .sflat Ti.sflatW ry v)) (sflatClaimGG r off sl rc bs):=by
  have hmem:(⟨bs,sl,.sflat⟩:Lvm.Typed.YReg)∈Ti.lay.yregs:=by
    have:(⟨bs,sl,.sflat⟩:Lvm.Typed.YReg) ∈
        Ti.lay.yregs.filter (fun r ↦ r.src == .sflat):=by
      rw [hf]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  have hA:RegAff Ti .sflat Ti.sflatW [(⟨bs,sl,.sflat⟩,0)]:=by
    refine ⟨by rw [hf]; rfl,fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨QD.ok_aligned hok _ hmem,Nat.zero_mod _,fun i hi ↦ (hw i hi).trans (Nat.zero_add i).symm⟩
  exact claimAt_above (v:=v) _ (regClaim_ok Pre Ti .sflat Ti.sflatW _ hA rc ry v
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hry) h)
theorem sflatClaim_ok (Pre:Mem→Prop) (Ti:Ty.TInst6) (hok:Ti.Ok) (bs:ℕ)
    (hf:(Ti.lay.yregs.filter fun r ↦ r.src == .sflat)=[⟨bs,Ty.relayRounds,.sflat⟩])
    (hw : ∀ p < 2 ^ Ty.relayRounds,Ti.sflatW (bs + p)=p) (rc:List C2) (ry:List E2)
    (v:E2) (hry:Ty.relayRounds≤ry.length) (h : ∀ M,Pre M→ rc.map (ev2 M)=ry) :
    ClaimAt Pre (Ty.recClaim (Ty.regClaimE Ti .sflat Ti.sflatW ry v)) (sflatClaimG rc bs) :=
  sflatClaim_okG 16 Ty.recOff Ty.relayRounds Pre Ti hok bs hf hw rc ry v hry h
def sigClaimG (rc:List C2) (bg:ℕ):List C2→Cell→BM C2 :=
  aboveG ⟨16,Ty.recOff⟩ (regClaimG rc [(QD.sigLog,bg,QD.sB)])
def sigClaimGG (r off sl sb:ℕ) (rc:List C2) (bg:ℕ):List C2→Cell→BM C2 :=
  aboveG ⟨r,off⟩ (regClaimG rc [(sl,bg,sb)])
theorem sigClaimG_eq_G:sigClaimG=sigClaimGG 16 Ty.recOff QD.sigLog QD.sB:=rfl
theorem sigClaim_okG (r off sl sb:ℕ) (hsb:sb % 2 ^ sl=0) (Pre:Mem→Prop) (Ti:Ty.TInst6)
    (hok:Ti.Ok) (bg:ℕ)
    (hf:(Ti.lay.yregs.filter fun r ↦ r.src == .sigma)=[⟨bg,sl,.sigma⟩])
    (hw : ∀ j < 2 ^ sl,Ti.sigmaW (bg + j)=sb + j) (rc:List C2) (ry:List E2)
    (v:E2) (hry:sl≤ry.length) (h : ∀ M,Pre M→ rc.map (ev2 M)=ry) :
    ClaimAt Pre (Ty.recClaimG r off (Ty.regClaimE Ti .sigma Ti.sigmaW ry v)) (sigClaimGG r off sl sb rc bg):=by
  have hmem:(⟨bg,sl,.sigma⟩:Lvm.Typed.YReg)∈Ti.lay.yregs:=by
    have:(⟨bg,sl,.sigma⟩:Lvm.Typed.YReg) ∈
        Ti.lay.yregs.filter (fun r ↦ r.src == .sigma):=by
      rw [hf]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  have hA:RegAff Ti .sigma Ti.sigmaW [(⟨bg,sl,.sigma⟩,sb)]:=by
    refine ⟨by rw [hf]; rfl,fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨QD.ok_aligned hok _ hmem,hsb,hw⟩
  exact claimAt_above (v:=v) _ (regClaim_ok Pre Ti .sigma Ti.sigmaW _ hA rc ry v
    (fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact hry) h)
theorem sigClaim_ok (Pre:Mem→Prop) (Ti:Ty.TInst6) (hok:Ti.Ok) (bg:ℕ)
    (hf:(Ti.lay.yregs.filter fun r ↦ r.src == .sigma)=[⟨bg,QD.sigLog,.sigma⟩])
    (hw : ∀ j < 2 ^ QD.sigLog,Ti.sigmaW (bg + j)=QD.sB + j) (rc:List C2) (ry:List E2)
    (v:E2) (hry:QD.sigLog≤ry.length) (h : ∀ M,Pre M→ rc.map (ev2 M)=ry) :
    ClaimAt Pre (Ty.recClaim (Ty.regClaimE Ti .sigma Ti.sigmaW ry v)) (sigClaimG rc bg) :=
  sigClaim_okG 16 Ty.recOff QD.sigLog QD.sB (by decide) Pre Ti hok bg hf hw rc ry v hry h
def termP:List (E2 × E2)→ℕ→E2
  | [],_ => 1
  | f :: fs,l => (if l % 2=1 then f.2 else f.1) * termP fs (l / 2)
def fpE:List E2→List E2→List (E2 × E2)
  | a :: as,y :: ys => ((1 + a) * (1 + y),a * y) :: fpE as ys
  | a :: as,[] => (1 + a,a) :: fpE as []
  | [],ys => ys.map fun y ↦ (1 + y,y)
theorem termP_ones : ∀ (y:List E2) (l:ℕ),termP (y.map fun y ↦ (1 + y,y)) l=E2V.eqAtF y l
  | [],_ => rfl
  | y0 :: y,l => by
    rw [List.map_cons,termP,termP_ones y]
    rfl
theorem termP_fpE : ∀ (a y:List E2) (l:ℕ),
    termP (fpE a y) l=E2V.eqAtF a l * E2V.eqAtF y l
  | a0 :: a,y0 :: y,l => by
    simp only [fpE,termP,termP_fpE a y,E2V.eqAtF]
    split_ifs <;> ring
  | a0 :: a,[],l => by
    simp only [fpE,termP,termP_fpE a [],E2V.eqAtF]
    split_ifs <;> ring
  | [],y,l => by rw [fpE,termP_ones]; exact (one_mul _).symm
noncomputable def ltS (fs:List (E2 × E2)) (N:ℕ):E2 := ∑ l∈Finset.range N,termP fs l
theorem natCast_E2 (N:ℕ):(N:E2)=if N % 2=1 then 1 else 0:=by
  conv_lhs => rw [← Nat.div_add_mod N 2]
  push_cast
  rw [two_E2,zero_mul,zero_add]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]
theorem ltS_nil (N:ℕ):ltS [] N=if N % 2=1 then 1 else 0:=by
  rw [ltS,← natCast_E2]
  simp [termP]
theorem ltS_cons (f:E2 × E2) (fs:List (E2 × E2)) (N:ℕ) :
    ltS (f :: fs) N=(f.1 + f.2) * ltS fs (N / 2) +
      if N % 2=1 then f.1 * termP fs (N / 2) else 0:=by
  have hev : ∀ n,∑ l∈Finset.range (2 * n),termP (f :: fs) l=(f.1 + f.2) * ltS fs n:=by
    intro n
    rw [E2V.sum_range_two_mulW,ltS,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [termP]
    rw [if_neg (by omega),if_pos (by omega),show 2 * w / 2=w by omega,
      show (2 * w + 1) / 2=w by omega]
    ring
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · obtain ⟨n,rfl⟩ : ∃ n,N=2 * n:=⟨N / 2,by omega⟩
    rw [ltS,hev,if_neg (by omega),add_zero,show 2 * n / 2=n by omega]
  · obtain ⟨n,rfl⟩ : ∃ n,N=2 * n + 1:=⟨N / 2,by omega⟩
    rw [ltS,Finset.sum_range_succ,hev,if_pos h,show (2 * n + 1) / 2=n by omega]
    simp only [termP]
    rw [if_neg (by omega),show 2 * n / 2=n by omega]
def fpG (z:C2):List C2→List C2→BM (List (C2 × C2))
  | a :: as,y :: ys => g2One a >>= fun a1 ↦ g2One y >>= fun y1 ↦ g2Mul a1 y1 z >>= fun p0 ↦
      g2Mul a y z >>= fun p1 ↦ fpG z as ys >>= fun r ↦ pure ((p0,p1) :: r)
  | a :: as,[] => g2One a >>= fun a1 ↦ fpG z as [] >>= fun r ↦ pure ((a1,a) :: r)
  | [],ys => mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1,y)) ys
def pairsV (M:Mem) (fs:List (C2 × C2)):List (E2 × E2):=fs.map fun f ↦ (ev2 M f.1,ev2 M f.2)
theorem pairsV_cons (f:C2 × C2) (fs:List (C2 × C2)) :
    pairsV M (f :: fs)=(ev2 M f.1,ev2 M f.2) :: pairsV M fs:=rfl
theorem pairsV_nil:pairsV M []=[]:=rfl
theorem ev2_onePlus {r a:C2} (h:r.val M=1 + a.val M):ev2 M r=1 + ev2 M a:=by
  simp [ev2,h,FE2.toE2_add]
theorem hs_onesG : ∀ (ys:List C2),Hs c M (mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1,y)) ys)
    fun fs ↦ pairsV M fs=(ys.map (ev2 M)).map fun y ↦ (1 + y,y)
  | [] => hs_pure rfl
  | y :: ys => by
    refine hs_bind (P:=fun b:C2 × C2 ↦ ev2 M b.1=1 + ev2 M y∧b.2=y)
      (hs_bind (hs_g2One y) fun y1 hy1 ↦ hs_pure ⟨ev2_onePlus hy1,rfl⟩) fun b hb ↦
        hs_bind (hs_onesG ys) fun r hr ↦ hs_pure ?_
    rw [pairsV_cons,hr,hb.1,hb.2,List.map_cons,List.map_cons]
theorem hs_fpG {z:C2} (hz:z.val M=0) : ∀ (as ys:List C2),
    Hs c M (fpG z as ys) fun fs ↦ pairsV M fs=fpE (as.map (ev2 M)) (ys.map (ev2 M))
  | a :: as,y :: ys => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_g2One y) fun y1 hy1 ↦
      hs_bind (hs_g2Mul a1 y1 z) fun p0 hp0 ↦ hs_bind (hs_g2Mul a y z) fun p1 hp1 ↦
        hs_bind (hs_fpG hz as ys) fun r hr ↦ hs_pure (by
          rw [pairsV_cons,hr,ev2_mul hp0,ev2_mul hp1,ev2_onePlus ha1,ev2_onePlus hy1,
            ev2_of_zero hz,add_zero,add_zero,List.map_cons,List.map_cons,fpE])
  | a :: as,[] => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_fpG hz as []) fun r hr ↦ hs_pure (by
      rw [pairsV_cons,hr,ev2_onePlus ha1,List.map_cons,List.map_nil,fpE])
  | [],ys => by
    rw [fpG]
    exact hs_mono (hs_onesG ys) fun fs h ↦ by rw [h,List.map_nil,fpE]
def ltG (z one:C2):List (C2 × C2)→ℕ→BM (C2 × C2)
  | [],N => pure (if N % 2=1 then one else z,one)
  | f :: fs,N => ltG z one fs (N / 2) >>= fun tp ↦ g2Add f.1 f.2 >>= fun s ↦
      g2Mul s tp.1 z >>= fun t0 ↦
        if N % 2=1 then g2Mul f.1 tp.2 t0 >>= fun t ↦ g2Mul f.2 tp.2 z >>= fun p ↦ pure (t,p)
        else g2Mul f.1 tp.2 z >>= fun p ↦ pure (t0,p)
theorem hs_ltG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) :
    ∀ (fs:List (C2 × C2)) (N:ℕ),Hs c M (ltG z one fs N) fun tp ↦
      ev2 M tp.1=ltS (pairsV M fs) N∧ev2 M tp.2=termP (pairsV M fs) N
  | [],N => hs_pure (by
      rw [pairsV_nil,ltS_nil]
      refine ⟨?_,by rw [hone]; rfl⟩
      split_ifs <;> simp [hone,ev2_of_zero hz])
  | f :: fs,N => by
    refine hs_bind (hs_ltG hz hone fs (N / 2)) fun tp htp ↦ hs_bind (hs_g2Add f.1 f.2) fun s hs ↦
      hs_bind (hs_g2Mul s tp.1 z) fun t0 ht0 ↦ ?_
    have e0:ev2 M t0=(ev2 M f.1 + ev2 M f.2) * ltS (pairsV M fs) (N / 2):=by
      rw [ev2_mul ht0,ev2_add hs,htp.1,ev2_of_zero hz,add_zero]
    by_cases hN:N % 2=1
    · simp only [hN,if_true]
      exact hs_bind (hs_g2Mul f.1 tp.2 t0) fun t ht ↦ hs_bind (hs_g2Mul f.2 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [ev2_mul ht,e0,htp.2,pairsV_cons,ltS_cons,if_pos hN]; ring,
          by rw [ev2_mul hp,htp.2,ev2_of_zero hz,add_zero,pairsV_cons,termP,if_pos hN]⟩
    · simp only [hN,if_false]
      exact hs_bind (hs_g2Mul f.1 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [e0,pairsV_cons,ltS_cons,if_neg hN,add_zero],
          by rw [ev2_mul hp,htp.2,ev2_of_zero hz,add_zero,pairsV_cons,termP,if_neg hN]⟩
theorem laneW_eq (lam p:List E2) {N t m:ℕ} (n:ℕ) (ht:t % 2 ^ m=0) (hN:N≤2 ^ m)
    (pt:List E2) :
    ∑ l∈Finset.range N,E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt =
      eqPt p (pt.take p.length) * E2V.eqAtF (((pt.drop p.length).take n).drop m) (t / 2 ^ m) *
        ltS (fpE lam (((pt.drop p.length).take n).take m)) N:=by
  rw [ltS,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl':l < 2 ^ m:=lt_of_lt_of_le (Finset.mem_range.mp hl) hN
  rw [eqPt_append,eqPt_comm (E2V.bitsF (t + l) n),eqPt_bitsF,eqAtF_aligned ht hl',termP_fpE]
  ring
def laneSumG (lc pc:List C2) (N t m n:ℕ) (x:List C2) (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqPtG z one pc (x.take pc.length) >>= fun e1 ↦
      eqAtG z one (((x.drop pc.length).take n).drop m) (t / 2 ^ m) >>= fun e2 ↦
        fpG z lc (((x.drop pc.length).take n).take m) >>= fun fs ↦ ltG z one fs N >>= fun tp ↦
          g2Mul e1 e2 z >>= fun u ↦ g2Mul u tp.1 z
theorem laneClaim_ok (Pre:Mem→Prop) (lc pc:List C2) (lam p:List E2) {N t m:ℕ} (n:ℕ)
    (v:E2) (ht:t % 2 ^ m=0) (hN:N≤2 ^ m)
    (h : ∀ M,Pre M→lc.map (ev2 M)=lam∧pc.map (ev2 M)=p) :
    ClaimAt Pre ((fun pt ↦ ∑ l∈Finset.range N,
      E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt),v) (laneSumG lc pc N t m n):=by
  intro c M hP x gate _
  obtain ⟨hl,hp⟩:=h M hP
  have hlen:pc.length=p.length:=by rw [← hp,List.length_map]
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqPtG hz (ev2_one' hone) _ _) fun e1 h1 ↦
      hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun e2 h2 ↦ hs_bind (hs_fpG hz _ _) fun fs hfs ↦
        hs_bind (hs_ltG hz (ev2_one' hone) fs N) fun tp htp ↦ hs_bind (hs_g2Mul e1 e2 z)
          fun u hu ↦ hs_mono (hs_g2Mul u tp.1 z) fun o ho ↦ ?_)
  show ev2 M o = ∑ l∈Finset.range N,E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n)
    (x.map (ev2 M))
  rw [laneW_eq lam p n ht hN,ev2_mul ho,ev2_mul hu,ev2_of_zero hz,add_zero,add_zero,h1,h2,
    htp.1,hfs,hl,hp,← hlen]
  simp only [List.map_take,List.map_drop]
theorem cY_ok (Pre:Mem→Prop) (lk:SP.LinkOut) (lc pc:List C2)
    (h : ∀ M,Pre M→lc.map (ev2 M)=lk.1.drop 12∧pc.map (ev2 M)=lk.2.1.1) :
    ClaimAt Pre (SP.cY lk) (laneSumG lc pc 25 736 5 10) :=
  laneClaim_ok Pre lc pc _ _ 10 _ (by norm_num) (by norm_num) h
theorem cIn_ok (Pre:Mem→Prop) (lk:SP.LinkOut) (lc pc:List C2)
    (h : ∀ M,Pre M→lc.map (ev2 M)=lk.1.drop 12∧pc.map (ev2 M)=lk.2.1.1) :
    ClaimAt Pre (SP.cIn lk) (laneSumG lc pc 25 512 5 10) :=
  laneClaim_ok Pre lc pc _ _ 10 _ (by norm_num) (by norm_num) h
theorem cX_ok (Pre:Mem→Prop) (lk:SP.LinkOut) (lc pc:List C2)
    (h : ∀ M,Pre M→lc.map (ev2 M)=lk.1.drop 12∧pc.map (ev2 M)=lk.2.1.1.take 10) :
    ClaimAt Pre (SP.cX lk) (laneSumG lc pc 17 2848 5 12) :=
  laneClaim_ok Pre lc pc _ _ 12 _ (by norm_num) (by norm_num) h
end Lvm6.QC
end

-- Lvm6QCFinM.lean
section
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK
variable {c:Ctx} {M:Mem}
noncomputable def cmF (ρ lam Y:List E2) (c X L:ℕ):E2 :=
  ∑ x∈Finset.range X,∑ l∈Finset.range L,
    E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF Y (17 * x + l + c)
theorem cmF_congr (ρ lam Y:List E2) {c c' X X' L L':ℕ} (h1:c=c') (h2:X=X') (h3:L=L') :
    cmF ρ lam Y c X L=cmF ρ lam Y c' X' L':=by
  subst h1 h2 h3; rfl
def cmHd:List E2→ℕ→E2
  | [],_ => 1
  | r :: _,a => if a=1 then r else 1 + r
theorem eqAtF_two (ρ:List E2) (x a:ℕ) (ha:a < 2) :
    E2V.eqAtF ρ (2 * x + a)=cmHd ρ a * E2V.eqAtF ρ.tail x:=by
  cases ρ with
  | nil => simp [cmHd,E2V.eqAtF]
  | cons r rs =>
    rw [E2V.eqAtF_succ,show (2 * x + a) / 2=x by omega,List.tail_cons]
    simp only [cmHd]
    by_cases h:a=1
    · rw [if_pos (by omega),if_pos h]
    · rw [if_neg (by omega),if_neg h]
def cmHalf (X a:ℕ):ℕ:=(X + 1 - a) / 2
theorem sum_par (g:ℕ→E2) (X:ℕ) :
    ∑ x∈Finset.range X,g x = ∑ x∈Finset.range (cmHalf X 0),g (2 * x + 0) +
      ∑ x∈Finset.range (cmHalf X 1),g (2 * x + 1):=by
  simp only [cmHalf,add_zero,Nat.sub_zero,Nat.add_sub_cancel]
  rcases Nat.even_or_odd' X with ⟨n,rfl | rfl⟩
  · rw [E2V.sum_range_two_mulW,Finset.sum_add_distrib,show (2 * n + 1) / 2=n by omega,
      show 2 * n / 2=n by omega]
  · rw [Finset.sum_range_succ,E2V.sum_range_two_mulW,Finset.sum_add_distrib,
      show (2 * n + 1 + 1) / 2=n + 1 by omega,show (2 * n + 1) / 2=n by omega,
      Finset.sum_range_succ]
    ring
theorem sum2_par (g:ℕ→ℕ→E2) (X L:ℕ) :
    ∑ x∈Finset.range X,∑ l∈Finset.range L,g x l =
      ∑ x∈Finset.range (cmHalf X 0),∑ l∈Finset.range (cmHalf L 0),g (2 * x + 0) (2 * l + 0) +
      ∑ x∈Finset.range (cmHalf X 0),∑ l∈Finset.range (cmHalf L 1),g (2 * x + 0) (2 * l + 1) +
      (∑ x∈Finset.range (cmHalf X 1),∑ l∈Finset.range (cmHalf L 0),g (2 * x + 1) (2 * l + 0) +
      ∑ x∈Finset.range (cmHalf X 1),∑ l∈Finset.range (cmHalf L 1),g (2 * x + 1) (2 * l + 1)):=by
  rw [sum_par (fun x ↦ ∑ l∈Finset.range L,g x l) X]
  simp only [sum_par (g _) L,Finset.sum_add_distrib]
def cmW (ρ lam:List E2) (y:E2) (c a b:ℕ):E2 :=
  cmHd ρ a * cmHd lam b * (if (a + b + c) % 2=1 then y else 1 + y)
theorem cmF_cons (ρ lam Y:List E2) (y:E2) (c X L:ℕ) :
    cmF ρ lam (y :: Y) c X L =
      cmW ρ lam y c 0 0 * cmF ρ.tail lam.tail Y ((17 * 0 + 0 + c) / 2) (cmHalf X 0) (cmHalf L 0) +
      cmW ρ lam y c 0 1 * cmF ρ.tail lam.tail Y ((17 * 0 + 1 + c) / 2) (cmHalf X 0) (cmHalf L 1) +
      (cmW ρ lam y c 1 0 * cmF ρ.tail lam.tail Y ((17 * 1 + 0 + c) / 2) (cmHalf X 1) (cmHalf L 0) +
      cmW ρ lam y c 1 1 * cmF ρ.tail lam.tail Y ((17 * 1 + 1 + c) / 2) (cmHalf X 1) (cmHalf L 1)):=by
  have key : ∀ a b,a < 2→b < 2 → ∀ Xr Lr,(∑ x∈Finset.range Xr,∑ l∈Finset.range Lr,
      E2V.eqAtF ρ (2 * x + a) * E2V.eqAtF lam (2 * l + b) *
        E2V.eqAtF (y :: Y) (17 * (2 * x + a) + (2 * l + b) + c)) =
      cmW ρ lam y c a b * cmF ρ.tail lam.tail Y ((17 * a + b + c) / 2) Xr Lr:=by
    intro a b ha hb Xr Lr
    rw [cmF,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eqAtF_two ρ x a ha,eqAtF_two lam l b hb,E2V.eqAtF_succ,
      show (17 * (2 * x + a) + (2 * l + b) + c) / 2=17 * x + l + (17 * a + b + c) / 2 by omega]
    unfold cmW
    by_cases h:(a + b + c) % 2=1
    · rw [if_pos (show (17 * (2 * x + a) + (2 * l + b) + c) % 2=1 by omega),if_pos h]
      ring
    · rw [if_neg (show ¬ (17 * (2 * x + a) + (2 * l + b) + c) % 2=1 by omega),if_neg h]
      ring
  rw [cmF,sum2_par (fun x l ↦ E2V.eqAtF ρ x * E2V.eqAtF lam l * E2V.eqAtF (y :: Y) (17 * x + l + c))]
  rw [key 0 0 (by norm_num) (by norm_num),key 0 1 (by norm_num) (by norm_num),
    key 1 0 (by norm_num) (by norm_num),key 1 1 (by norm_num) (by norm_num)]
theorem cmF_nil (ρ lam:List E2) (c X L:ℕ) :
    cmF ρ lam [] c X L=ltS (fpE ρ []) X * ltS (fpE lam []) L:=by
  have h0 : ∀ n,E2V.eqAtF ([]:List E2) n=1:=fun _ ↦ rfl
  rw [cmF,ltS,ltS,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [termP_fpE,termP_fpE,h0,h0,h0]
  ring
noncomputable def cmTab (ρ lam Y:List E2) (X L j:ℕ):E2 :=
  cmF ρ lam Y (j / 4) (X + j / 2 % 2) (L + j % 2)
def cmIdx (a b c X' L' X L:ℕ):ℕ :=
  (17 * a + b + c) / 2 * 4 + (cmHalf X' a - X / 2) * 2 + (cmHalf L' b - L / 2)
private theorem half_digit (u d a : ℕ) (hd : d < 2) (ha : a < 2) :
    u/2 ≤ cmHalf (u+d) a ∧ cmHalf (u+d) a - u/2 ≤ 1 := by
  unfold cmHalf
  lia
private theorem unpack_digits (q x y r s : ℕ) (hx : x ≤ r ∧ r-x ≤ 1)
    (hy : y ≤ s ∧ s-y ≤ 1) :
    let k := q*4+(r-x)*2+(s-y)
    q=k/4 ∧ r=x+k/2%2 ∧ s=y+k%2 := by
  dsimp only
  lia
theorem cmTab_cons (ρ lam Y:List E2) (y:E2) (X L i:ℕ) :
    cmTab ρ lam (y :: Y) X L i =
      cmW ρ lam y (i / 4) 0 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 0 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      (cmW ρ lam y (i / 4) 1 0 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) +
      cmW ρ lam y (i / 4) 1 1 * cmTab ρ.tail lam.tail Y (X / 2) (L / 2)
        (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L)):=by
  have e : ∀ a b,a < 2→b < 2→cmF ρ.tail lam.tail Y ((17 * a + b + i / 4) / 2)
      (cmHalf (X + i / 2 % 2) a) (cmHalf (L + i % 2) b) =
      cmTab ρ.tail lam.tail Y (X / 2) (L / 2) (cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L):=by
    intro a b ha hb
    unfold cmTab cmIdx
    obtain ⟨hc,hx,hl⟩ := unpack_digits ((17*a+b+i/4)/2) _ _ _ _
      (half_digit X (i/2%2) a (Nat.mod_lt _ (by decide)) ha)
      (half_digit L (i%2) b (Nat.mod_lt _ (by decide)) hb)
    exact cmF_congr _ _ _ hc hx hl
  show cmF ρ lam (y :: Y) (i / 4) (X + i / 2 % 2) (L + i % 2)=_
  rw [cmF_cons,e 0 0 (by norm_num) (by norm_num),e 0 1 (by norm_num) (by norm_num),
    e 1 0 (by norm_num) (by norm_num),e 1 1 (by norm_num) (by norm_num)]
theorem cmIdx_lt {a b i X L:ℕ} (ha:a < 2) (hb:b < 2) (hi:i < 72) :
    cmIdx a b (i / 4) (X + i / 2 % 2) (L + i % 2) X L < 72:=by
  have pack (v p q : ℕ) (hv : v < 36) (hp : p ≤ 1) (hq : q ≤ 1) :
      v/2*4+p*2+q < 72 := by lia
  exact pack (17*a+b+i/4) _ _ (by lia)
    (half_digit X (i/2%2) a (Nat.mod_lt _ (by decide)) ha).2
    (half_digit L (i%2) b (Nat.mod_lt _ (by decide)) hb).2
theorem hs_mapB_eq {f:ℕ→BM C2} {g:ℕ→E2} : ∀ (l:List ℕ),
    (∀ i∈l,Hs c M (f i) fun o ↦ ev2 M o=g i) →
      Hs c M (mapB f l) fun os ↦ os.map (ev2 M)=l.map g
  | [],_ => hs_pure rfl
  | i :: l,h => hs_bind (h i (List.mem_cons_self ..)) fun o ho ↦
      hs_bind (hs_mapB_eq l fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) fun os hos ↦
        hs_pure (by rw [List.map_cons,List.map_cons,ho,hos])
theorem ev2_getD_tab {l:List C2} {g:ℕ→E2} {n j:ℕ} (h:l.map (ev2 M)=(List.range n).map g)
    (hj:j < n) (z:C2):ev2 M (l.getD j z)=g j:=by
  have hl:l.length=n:=by simpa using congrArg List.length h
  have h2:=congrArg (fun l' ↦ l'[j]?) h
  simp only [List.getElem?_map,List.getElem?_range hj,List.getElem?_eq_getElem (hl ▸ hj),
    Option.map_some,Option.some.injEq] at h2
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hl ▸ hj),Option.getD_some,h2]
def cmHdC (one:C2):List C2→BM (C2 × C2)
  | [] => pure (one,one)
  | r :: _ => g2One r >>= fun r1 ↦ pure (r1,r)
theorem hs_cmHdC {one:C2} (hone:ev2 M one=1) : ∀ ρc:List C2,Hs c M (cmHdC one ρc) fun p ↦
    ev2 M p.1=cmHd (ρc.map (ev2 M)) 0∧ev2 M p.2=cmHd (ρc.map (ev2 M)) 1
  | [] => hs_pure ⟨by simp [cmHd,hone],by simp [cmHd,hone]⟩
  | r :: _ => hs_bind (hs_g2One r) fun r1 h1 ↦ hs_pure ⟨by simp [cmHd,ev2_onePlus h1],by simp [cmHd]⟩
def cmSel (z:C2) (ws:List (C2 × C2)) (a b e:ℕ):C2 :=
  if e % 2=1 then (ws.getD (2 * a + b) (z,z)).2 else (ws.getD (2 * a + b) (z,z)).1
def cmEntryG (z:C2) (ws:List (C2 × C2)) (nxt:List C2) (X L i:ℕ):BM C2 :=
  g2Mul (cmSel z ws 0 0 (0 + 0 + i / 4)) (nxt.getD (cmIdx 0 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z)
      z >>= fun t1 ↦
    g2Mul (cmSel z ws 0 1 (0 + 1 + i / 4))
      (nxt.getD (cmIdx 0 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t1 >>= fun t2 ↦
    g2Mul (cmSel z ws 1 0 (1 + 0 + i / 4))
      (nxt.getD (cmIdx 1 0 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t2 >>= fun t3 ↦
    g2Mul (cmSel z ws 1 1 (1 + 1 + i / 4))
      (nxt.getD (cmIdx 1 1 (i / 4) (X + i / 2 % 2) (L + i % 2) X L) z) t3
def cmLevelG (z one:C2) (ρc lc:List C2) (y:C2) (X L:ℕ) (nxt:List C2):BM (List C2) :=
  cmHdC one ρc >>= fun hr ↦ cmHdC one lc >>= fun hl ↦ g2One y >>= fun y1 ↦
    g2Mul hr.1 hl.1 z >>= fun u00 ↦ g2Mul hr.1 hl.2 z >>= fun u01 ↦
    g2Mul hr.2 hl.1 z >>= fun u10 ↦ g2Mul hr.2 hl.2 z >>= fun u11 ↦
    g2Mul u00 y1 z >>= fun w000 ↦ g2Mul u00 y z >>= fun w001 ↦
    g2Mul u01 y1 z >>= fun w010 ↦ g2Mul u01 y z >>= fun w011 ↦
    g2Mul u10 y1 z >>= fun w100 ↦ g2Mul u10 y z >>= fun w101 ↦
    g2Mul u11 y1 z >>= fun w110 ↦ g2Mul u11 y z >>= fun w111 ↦
    mapB (cmEntryG z [(w000,w001),(w010,w011),(w100,w101),(w110,w111)] nxt X L)
      (List.range 72)
theorem hs_cmLevelG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) (ρc lc:List C2) (y:C2)
    (X L:ℕ) (nxt:List C2) (Y:List E2)
    (hn:nxt.map (ev2 M)=(List.range 72).map
      (cmTab (ρc.map (ev2 M)).tail (lc.map (ev2 M)).tail Y (X / 2) (L / 2))) :
    Hs c M (cmLevelG z one ρc lc y X L nxt) fun t ↦
      t.map (ev2 M)=(List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (ev2 M y :: Y) X L):=by
  have z0:=ev2_of_zero hz
  refine hs_bind (hs_cmHdC hone ρc) fun hr hhr ↦ hs_bind (hs_cmHdC hone lc) fun hl hhl ↦
    hs_bind (hs_g2One y) fun y1 hy1 ↦
    hs_bind (hs_g2Mul _ _ z) fun u00 h00 ↦ hs_bind (hs_g2Mul _ _ z) fun u01 h01 ↦
    hs_bind (hs_g2Mul _ _ z) fun u10 h10 ↦ hs_bind (hs_g2Mul _ _ z) fun u11 h11 ↦
    hs_bind (hs_g2Mul _ _ z) fun w000 g000 ↦ hs_bind (hs_g2Mul _ _ z) fun w001 g001 ↦
    hs_bind (hs_g2Mul _ _ z) fun w010 g010 ↦ hs_bind (hs_g2Mul _ _ z) fun w011 g011 ↦
    hs_bind (hs_g2Mul _ _ z) fun w100 g100 ↦ hs_bind (hs_g2Mul _ _ z) fun w101 g101 ↦
    hs_bind (hs_g2Mul _ _ z) fun w110 g110 ↦ hs_bind (hs_g2Mul _ _ z) fun w111 g111 ↦ ?_
  set ρ:=ρc.map (ev2 M)
  set lam:=lc.map (ev2 M)
  have hy:ev2 M y1=1 + ev2 M y:=ev2_onePlus hy1
  have hsel : ∀ a b k,a < 2→b < 2→ev2 M (cmSel z [(w000,w001),(w010,w011),(w100,w101),
      (w110,w111)] a b (a + b + k))=cmW ρ lam (ev2 M y) k a b:=by
    intro a b k ha hb
    unfold cmSel cmW
    rcases (by omega:a=0∨a=1) with rfl | rfl <;> rcases (by omega:b=0∨b=1) with rfl | rfl
    all_goals
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,List.getD_cons_zero,
        List.getD_cons_succ]
      split_ifs
      all_goals
        first
        | rw [ev2_mul g001,ev2_mul h00,hhr.1,hhl.1,z0]; ring
        | rw [ev2_mul g000,ev2_mul h00,hhr.1,hhl.1,hy,z0]; ring
        | rw [ev2_mul g011,ev2_mul h01,hhr.1,hhl.2,z0]; ring
        | rw [ev2_mul g010,ev2_mul h01,hhr.1,hhl.2,hy,z0]; ring
        | rw [ev2_mul g101,ev2_mul h10,hhr.2,hhl.1,z0]; ring
        | rw [ev2_mul g100,ev2_mul h10,hhr.2,hhl.1,hy,z0]; ring
        | rw [ev2_mul g111,ev2_mul h11,hhr.2,hhl.2,z0]; ring
        | rw [ev2_mul g110,ev2_mul h11,hhr.2,hhl.2,hy,z0]; ring
  refine hs_mapB_eq (List.range 72) fun i hi ↦ ?_
  have hi':i < 72:=List.mem_range.mp hi
  refine hs_bind (hs_g2Mul _ _ z) fun t1 h1 ↦ hs_bind (hs_g2Mul _ _ t1) fun t2 h2 ↦
    hs_bind (hs_g2Mul _ _ t2) fun t3 h3 ↦ hs_mono (hs_g2Mul _ _ t3) fun t4 h4 ↦ ?_
  rw [ev2_mul h4,ev2_mul h3,ev2_mul h2,ev2_mul h1,z0,
    hsel 0 0 _ (by norm_num) (by norm_num),hsel 0 1 _ (by norm_num) (by norm_num),
    hsel 1 0 _ (by norm_num) (by norm_num),hsel 1 1 _ (by norm_num) (by norm_num),
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,
    ev2_getD_tab hn (cmIdx_lt (by norm_num) (by norm_num) hi') z,cmTab_cons]
  ring
def cmTabG (z one:C2):List C2→List C2→List C2→ℕ→ℕ→BM (List C2)
  | ρc,lc,[],X,L => fpG z ρc [] >>= fun fr ↦ fpG z lc [] >>= fun fl ↦
      ltG z one fr X >>= fun r0 ↦ ltG z one fr (X + 1) >>= fun r1 ↦
      ltG z one fl L >>= fun l0 ↦ ltG z one fl (L + 1) >>= fun l1 ↦
      g2Mul r0.1 l0.1 z >>= fun p00 ↦ g2Mul r0.1 l1.1 z >>= fun p01 ↦
      g2Mul r1.1 l0.1 z >>= fun p10 ↦ g2Mul r1.1 l1.1 z >>= fun p11 ↦
      pure ((List.range 72).map fun j ↦
        if j / 2 % 2=1 then (if j % 2=1 then p11 else p10) else (if j % 2=1 then p01 else p00))
  | ρc,lc,y :: Y,X,L => cmTabG z one ρc.tail lc.tail Y (X / 2) (L / 2) >>= fun nxt ↦
      cmLevelG z one ρc lc y X L nxt
theorem hs_cmTabG {z one:C2} (hz:z.val M=0) (hone:ev2 M one=1) :
    ∀ (Yc ρc lc:List C2) (X L:ℕ),Hs c M (cmTabG z one ρc lc Yc X L) fun t ↦
      t.map (ev2 M)=(List.range 72).map (cmTab (ρc.map (ev2 M)) (lc.map (ev2 M)) (Yc.map (ev2 M)) X L)
  | [],ρc,lc,X,L => by
    have z0:=ev2_of_zero hz
    refine hs_bind (hs_fpG hz ρc []) fun fr hfr ↦ hs_bind (hs_fpG hz lc []) fun fl hfl ↦
      hs_bind (hs_ltG hz hone fr X) fun r0 hr0 ↦ hs_bind (hs_ltG hz hone fr (X + 1)) fun r1 hr1 ↦
      hs_bind (hs_ltG hz hone fl L) fun l0 hl0 ↦ hs_bind (hs_ltG hz hone fl (L + 1)) fun l1 hl1 ↦
      hs_bind (hs_g2Mul _ _ z) fun p00 g00 ↦ hs_bind (hs_g2Mul _ _ z) fun p01 g01 ↦
      hs_bind (hs_g2Mul _ _ z) fun p10 g10 ↦ hs_bind (hs_g2Mul _ _ z) fun p11 g11 ↦ hs_pure ?_
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply,cmTab,List.map_nil,cmF_nil]
    rw [hfr] at hr0 hr1
    rw [hfl] at hl0 hl1
    simp only [List.map_nil] at hr0 hr1 hl0 hl1
    split_ifs with h1 h2 h2
    · rw [ev2_mul g11,hr1.1,hl1.1,z0,add_zero,h1,h2]
    · rw [ev2_mul g10,hr1.1,hl0.1,z0,add_zero,h1,show j % 2=0 by omega,add_zero]
    · rw [ev2_mul g01,hr0.1,hl1.1,z0,add_zero,show j / 2 % 2=0 by omega,h2,add_zero]
    · rw [ev2_mul g00,hr0.1,hl0.1,z0,add_zero,show j / 2 % 2=0 by omega,
        show j % 2=0 by omega,add_zero,add_zero]
  | y :: Y,ρc,lc,X,L =>
    hs_bind (hs_cmTabG hz hone Y ρc.tail lc.tail (X / 2) (L / 2)) fun nxt hn ↦
      hs_cmLevelG hz hone ρc lc y X L nxt _ (by rw [hn,List.map_tail,List.map_tail])
theorem cMW_eqG (M r s X:ℕ) (hX:17 * X≤2 ^ r) (lam ρ pt:List E2) :
    ∑ i∈Finset.range 17 ×ˢ Finset.range X,E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt =
    E2V.eqAtF ((pt.take M).drop r) s * cmTab ρ lam ((pt.take M).take r) X 17 0:=by
  rw [show cmTab ρ lam ((pt.take M).take r) X 17 0 =
    cmF ρ lam ((pt.take M).take r) 0 X 17 from rfl,cmF,Finset.mul_sum,Finset.sum_product,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hx':=Finset.mem_range.mp hx
  have hl':=Finset.mem_range.mp hl
  have hlt:17 * x + l < 2 ^ r:=by omega
  rw [eqPt_comm,eqPt_bitsF,show 17 * x + l + 2 ^ r * s=2 ^ r * s + (17 * x + l) by ring,
    eqAtF_aligned (m:=r) (Nat.mul_mod_right _ _) hlt,Nat.mul_div_cancel_left _ (Nat.two_pow_pos r),
    add_zero]
  ring
theorem cMW_eq (lam ρ pt:List E2) :
    ∑ i∈Finset.range 17 ×ˢ Finset.range 3072,E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) pt =
    E2V.eqAtF ((pt.take 22).drop 16) 45 * cmTab ρ lam ((pt.take 22).take 16) 3072 17 0 :=
  cMW_eqG 22 16 45 3072 (by norm_num) lam ρ pt
theorem cM_weight (lk:SP.LinkOut) (pt:List E2) :
    (SP.cM lk).1 pt=E2V.eqAtF ((pt.take 22).drop 16) 45 *
      cmTab lk.2.1.1 (lk.1.drop 12) ((pt.take 22).take 16) 3072 17 0:=by
  rw [← cMW_eq]
  unfold SP.cM
  dsimp only
def cMGG (M r s X:ℕ) (lc ρc:List C2) (x:List C2) (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take M).drop r) s >>= fun sv ↦
      cmTabG z one ρc lc ((x.take M).take r) X 17 >>= fun t ↦ g2Mul sv (t.getD 0 z) z
def cMG (lc ρc:List C2) (x:List C2) (gate:Cell):BM C2 :=
  g2Zero ⟨gate,gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqAtG z one ((x.take 22).drop 16) 45 >>= fun s ↦
      cmTabG z one ρc lc ((x.take 22).take 16) 3072 17 >>= fun t ↦ g2Mul s (t.getD 0 z) z
theorem cMG_eq_G:cMG=cMGG 22 16 45 3072:=rfl
theorem cM_okG (M r s X:ℕ) (hX:17 * X≤2 ^ r) (Pre:Mem→Prop) (lam ρ:List E2) (v:E2)
    (lc ρc:List C2) (h : ∀ M,Pre M→lc.map (ev2 M)=lam∧ρc.map (ev2 M)=ρ) :
    ClaimAt Pre ((fun pt ↦ ∑ i∈Finset.range 17 ×ˢ Finset.range X,E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) pt),v) (cMGG M r s X lc ρc):=by
  intro c Mm hP x gate _
  obtain ⟨hl,hr⟩:=h Mm hP
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun sv hs ↦
      hs_bind (hs_cmTabG hz (ev2_one' hone) _ ρc lc X 17) fun t ht ↦
        hs_mono (hs_g2Mul sv (t.getD 0 z) z) fun o ho ↦ ?_)
  show ev2 Mm o = ∑ i∈Finset.range 17 ×ˢ Finset.range X,E2V.eqAtF lam i.1 * E2V.eqAtF ρ i.2 *
      eqPt (E2V.bitsF (17 * i.2 + i.1 + 2 ^ r * s) M) (x.map (ev2 Mm))
  rw [cMW_eqG M r s X hX,ev2_mul ho,ev2_of_zero hz,add_zero,hs,ev2_getD_tab ht (by norm_num) z,hl,hr]
  simp only [List.map_take,List.map_drop]
theorem cM_ok (Pre:Mem→Prop) (lk:SP.LinkOut) (lc ρc:List C2)
    (h : ∀ M,Pre M→lc.map (ev2 M)=lk.1.drop 12∧ρc.map (ev2 M)=lk.2.1.1) :
    ClaimAt Pre (SP.cM lk) (cMG lc ρc) :=
  cM_okG 22 16 45 3072 (by norm_num) Pre _ _ _ lc ρc h
end Lvm6.QC
end
