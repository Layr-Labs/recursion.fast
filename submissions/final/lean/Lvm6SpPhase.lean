import Lvm6AsmProg
import Lvm6KProgS6
import Lvm6KTreeSpec
import Lvm6KNoCommit
import Lvm6SpProg
import Lvm6PlaceSp
import Lvm6AsmSpec
import Lvm6QKFollow
import Lvm6KMultiSponge
import Lvm6KBridge
import LvmE2VKS
import Lvm6MultiaffPhases
import Lvm6MultiaffSponge

-- Lvm6KS6.lean
section
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack
theorem treeProgS6_eq (sh:Lvm6.Shape) (x:Lvm6.Hdr) :
    treeProgS6 sh x=if TreeShapeOK sh then treeProgS29 sh x else VerifierProgram.fail:=rfl
theorem treeSpecS6:Stmt.treeSpec treeProgS6:=by
  intro sh x
  rw [treeProgS6_eq]
  split_ifs
  · exact treeSpecS sh x
  · intro C R G _ _
    exact ⟨Spec.fail⟩
theorem treeProgS6_noCommit (sh:Lvm6.Shape) (x:Lvm6.Hdr):Stmt.noCommit (treeProgS6 sh x):=by
  have h:(treeProgS6 sh x).NoCommit:=by
    unfold treeProgS6
    split_ifs
    · exact nc_bind' (nc_treeProg _) fun _ ↦ nc_ret _
    · trivial
    · trivial
  exact fun _ _ hl ↦ h.reach_commits hl
def FollowsQ {α:Type} (Q:α→Prop):VerifierProgram α→List Op→Prop
  | .ret a,os => os=[]∧Q a
  | .fail,_ => True
  | .grind _ _,_ => False
  | .read k,os => os.head? = some .rd ∧ ∀ x,FollowsQ Q (k x) os.tail
  | .sample k,os => os.head? = some .smp ∧ ∀ c,FollowsQ Q (k c) os.tail
  | .commit ht w k,os => os.head? = some (.cap ht w)∧FollowsQ Q k os.tail
  | .query i _ k,os => os.head? = some (.opn i) ∧ ∀ r,FollowsQ Q (k r) os.tail
section FollowsQ
variable {α β:Type}
theorem FollowsQ.follows {Q:α→Prop} :
    ∀ {p:VerifierProgram α} {os:List Op},FollowsQ Q p os→Follows p os
  | .ret _,_,h => h.1
  | .fail,_,_ => trivial
  | .grind _ _,_,h => h.elim
  | .read _,_,h => ⟨h.1,fun x ↦ (h.2 x).follows⟩
  | .sample _,_,h => ⟨h.1,fun c ↦ (h.2 c).follows⟩
  | .commit _ _ _,_,h => ⟨h.1,h.2.follows⟩
  | .query _ _ _,_,h => ⟨h.1,fun r ↦ (h.2 r).follows⟩
theorem FollowsQ.bind {Q:α→Prop} {R:β→Prop} {p:VerifierProgram α}
    {f:α→VerifierProgram β} {o₁ o₂:List Op} (hp:FollowsQ Q p o₁)
    (hf : ∀ a,Q a→FollowsQ R (f a) o₂):FollowsQ R (p >>= f) (o₁ ++ o₂):=by
  show FollowsQ R (p.bind f) (o₁ ++ o₂)
  induction p generalizing o₁ with
  | ret a =>
    have h:o₁=[]∧Q a:=hp
    obtain ⟨h1,h2⟩:=h
    subst h1; exact hf a h2
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun r ↦ ih r (h2 r)⟩
theorem FollowsQ.cast {Q:α→Prop} {p:VerifierProgram α} {o o':List Op}
    (h:FollowsQ Q p o) (e:o=o'):FollowsQ Q p o':=e ▸ h
theorem fq_ret {Q:α→Prop} (a:α) (h:Q a):FollowsQ Q (pure a) []:=⟨rfl,h⟩
theorem FollowsQ.bind_pure {Q:α→Prop} {R:β→Prop} {p:VerifierProgram α} {g:α→β}
    {o:List Op} (hp:FollowsQ Q p o) (hg : ∀ a,Q a→R (g a)) :
    FollowsQ R (p >>= fun a ↦ pure (g a)) o :=
  (hp.bind (o₂:=[]) fun a ha ↦ fq_ret (g a) (hg a ha)).cast (List.append_nil o)
theorem fq_require (c:Prop) [Decidable c] :
    FollowsQ (fun _ ↦ True) (VerifierProgram.require c) []:=by
  unfold VerifierProgram.require
  split
  · exact ⟨rfl,trivial⟩
  · trivial
end FollowsQ
theorem fq_readScalar:FollowsQ (fun _ ↦ True) VerifierProgram.readScalar [.rd] :=
  ⟨rfl,fun _ ↦ ⟨rfl,trivial⟩⟩
theorem fq_sample:FollowsQ (fun _ ↦ True) VerifierProgram.sampleChallenge [.smp] :=
  ⟨rfl,fun _ ↦ ⟨rfl,trivial⟩⟩
theorem fq_e2Read:FollowsQ (fun _ ↦ True) e2Read [.rd]:=by
  unfold e2Read
  exact fq_readScalar.bind_pure fun _ _ ↦ trivial
theorem fq_kRead:FollowsQ (fun _ ↦ True) kRead [.rd]:=by
  unfold kRead
  exact fq_readScalar.bind_pure fun _ _ ↦ trivial
theorem fq_dDraw:FollowsQ (fun _ ↦ True) dDraw [.smp]:=by
  unfold dDraw
  exact fq_sample.bind_pure fun _ _ ↦ trivial
theorem fq_e2Reads : ∀ n,FollowsQ (fun xs:List E2 ↦ xs.length=n) (e2Reads n) (List.replicate n .rd)
  | 0 => ⟨rfl,rfl⟩
  | n + 1 => by
    unfold e2Reads
    exact fq_e2Read.bind fun _ _ ↦ (fq_e2Reads n).bind_pure fun xs h ↦ by simp [h]
theorem fq_kReads : ∀ n,FollowsQ (fun _ ↦ True) (kReads n) (List.replicate n .rd)
  | 0 => ⟨rfl,trivial⟩
  | n + 1 => by
    unfold kReads
    exact fq_kRead.bind fun _ _ ↦ (fq_kReads n).bind_pure fun _ _ ↦ trivial
theorem fq_dDraws : ∀ n,FollowsQ (fun xs:List E2 ↦ xs.length=n) (dDraws n) (List.replicate n .smp)
  | 0 => ⟨rfl,rfl⟩
  | n + 1 => by
    unfold dDraws
    exact fq_dDraw.bind fun _ _ ↦ (fq_dDraws n).bind_pure fun xs h ↦ by simp [h]
theorem fq_e2Sample (g:ℕ):FollowsQ (fun _ ↦ True) (e2Sample g) [.rd,.smp]:=by
  unfold e2Sample
  exact fq_readScalar.bind fun _ _ ↦ fq_sample.bind fun _ _ ↦
    (fq_require _).bind fun _ _ ↦ fq_ret _ trivial
theorem fq_gPoint (g n:ℕ):FollowsQ (fun xs:List E2 ↦ xs.length=n + 1) (gPoint g n)
    (.rd :: .smp :: List.replicate n .smp):=by
  unfold gPoint
  exact (fq_e2Sample g).bind fun _ _ ↦ (fq_dDraws n).bind_pure fun cs h ↦ by simp [h]
theorem fq_roundNone (c:ℕ) (claim:E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 (c + 2) claim none) (List.replicate (c + 1) .rd):=by
  simp only [roundPolyE2]
  exact (fq_e2Read.bind fun _ _ ↦ (fq_e2Reads _).bind_pure fun _ _ ↦ trivial).cast
    (by simp [List.replicate_succ])
theorem fq_roundSome (claim r:E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 3 claim (some r)) (List.replicate 2 .rd):=by
  simp only [roundPolyE2]
  exact (fq_e2Reads _).bind_pure fun _ _ ↦ trivial
def scOps (c n:ℕ):List Op:=(List.replicate n (List.replicate (c + 1) .rd ++ [.rd,.smp])).flatten
theorem fq_sumcheckE2 (g c:ℕ) : ∀ (n:ℕ) (claim:E2),
    FollowsQ (fun _ ↦ True) (sumcheckE2 g claim (c + 2) (List.replicate n none)) (scOps c n)
  | 0,_ => ⟨rfl,trivial⟩
  | n + 1,claim => by
    simp only [List.replicate_succ,sumcheckE2]
    exact ((fq_roundNone c claim).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_sumcheckE2 g c n _).bind_pure fun _ _ ↦ trivial).cast (List.append_assoc _ _ _).symm
def prOps (n:ℕ):List Op:=(List.replicate n (List.replicate 2 .rd ++ [.rd,.smp])).flatten
theorem fq_packRoundsN (g:ℕ) : ∀ (rs:List E2) (value:E2),
    FollowsQ (fun res:E2 × List E2 ↦ res.2.length=rs.length) (packRoundsN g rs value)
      (prOps rs.length)
  | [],_ => ⟨rfl,rfl⟩
  | r :: rs,value => by
    simp only [packRoundsN]
    exact ((fq_roundSome value r).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_packRoundsN g rs _).bind_pure fun res h ↦ by simp [h]).cast (List.append_assoc _ _ _).symm
theorem fq_layerTail (claim:KClaim E2) (s:E2) (point:List E2) (lv:List E2 × E2) (n:ℕ)
    (h:point.length=n) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=n) (layerTailE2N claim s point lv)
      (List.replicate 3 .rd ++ [.rd,.smp]):=by
  unfold layerTailE2N
  exact (fq_e2Reads 3).bind fun _ _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind_pure fun _ _ ↦ h
def layerOps (n:ℕ):List Op :=
  List.replicate 47 .rd ++ ([.rd,.smp] ++ (prOps n ++ (scOps 2 11 ++ (List.replicate 3 .rd ++ [.rd,.smp]))))
theorem fq_layer6 (κ step:ℕ) (claim:KClaim E2) (n:ℕ) (h:claim.point.length=n) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=n) (layer6 κ step claim) (layerOps n):=by
  subst h
  unfold layer6
  exact (fq_e2Reads 47).bind fun prod _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind fun s _ ↦ (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
      (fq_sumcheckE2 _ 2 11 vp.1).bind fun lv _ ↦ fq_layerTail claim s vp.2 lv _ hvp
theorem fq_layers6 (κ:ℕ) : ∀ (steps:List ℕ) (claim:KClaim E2) (n:ℕ),
    claim.point.length=n→FollowsQ (fun c:KClaim E2 ↦ c.point.length=n)
      (layers6 κ steps claim) (List.replicate steps.length (layerOps n)).flatten
  | [],_,_,h => ⟨rfl,h⟩
  | step :: steps,claim,n,h => by
    simp only [layers6]
    exact (fq_layer6 κ step claim n h).bind fun c hc ↦ fq_layers6 κ steps c n hc
theorem scOps_add (c k m:ℕ):scOps c (k + m)=scOps c k ++ scOps c m:=by
  simp only [scOps,List.replicate_add,List.flatten_append]
theorem fq_vacRoundsE2 (g c:ℕ) (claim:E2) : ∀ (n:ℕ),
    FollowsQ (fun _ ↦ True) (vacRoundsE2 g claim (c + 2) n) (scOps c n)
  | 0 => ⟨rfl,trivial⟩
  | n + 1 => by
    simp only [vacRoundsE2]
    exact ((fq_roundNone c claim).bind fun msg _ ↦ (fq_e2Sample g).bind fun x _ ↦
      (fq_vacRoundsE2 g c claim n).bind_pure fun _ _ ↦ trivial).cast (List.append_assoc _ _ _).symm
theorem fq_sumcheckVacE2 (g c k m:ℕ) (claim:E2) :
    FollowsQ (fun _ ↦ True) (sumcheckVacE2 g claim (c + 2) k m) (scOps c (k + m)):=by
  unfold sumcheckVacE2
  exact ((fq_sumcheckE2 g c k claim).bind fun r _ ↦
    (fq_vacRoundsE2 g c r.2 m).bind_pure fun _ _ ↦ trivial).cast (scOps_add c k m).symm
theorem fq_layer6K (κ step:ℕ) (claim:KClaim E2) (n:ℕ) (h:claim.point.length=n) :
    FollowsQ (fun c:KClaim E2 ↦ c.point.length=n) (layer6K κ step claim) (layerOps n):=by
  subst h
  unfold layer6K
  exact (fq_e2Reads 47).bind fun prod _ ↦ (fq_require _).bind fun _ _ ↦
    (fq_e2Sample _).bind fun s _ ↦ (fq_packRoundsN _ claim.point _).bind fun vp hvp ↦
      (fq_sumcheckVacE2 _ 2 8 3 vp.1).bind fun lv _ ↦ fq_layerTail claim s vp.2 lv _ hvp
def headOps (κ:ℕ):List Op :=
  (.rd :: .smp :: List.replicate 4 .smp) ++ (List.replicate 24 (layerOps (κ - 4))).flatten
theorem fq_kHead6 (κ:ℕ) (inst output:List E2) (hinst:inst.length=κ) :
    FollowsQ (fun _ ↦ True) (kHead6 κ inst output) (headOps κ):=by
  have h23:=fq_layers6 κ (List.range' 1 23)
  simp only [List.length_range'] at h23
  unfold kHead6
  exact ((fq_gPoint _ 4).bind fun _ _ ↦
    (fq_layer6K κ 0 _ (κ - 4) (by simp only [firstClaimT,List.length_drop,hinst])).bind fun c0 hc0 ↦
      (h23 c0 (κ - 4) hc0).bind_pure fun _ _ ↦ trivial).cast (by
        simp only [headOps,List.replicate_succ,List.flatten_cons,List.append_assoc])
def endOps:List Op:=scOps 1 8 ++ (List.replicate 64 .rd ++ [])
theorem fq_treeEnd6 (κ:ℕ) (claim:KClaim E2) :
    FollowsQ (fun _ ↦ True) (treeEnd6 κ claim) endOps:=by
  unfold treeEnd6
  exact (fq_sumcheckE2 _ 1 8 _).bind fun lv _ ↦ (fq_e2Reads 64).bind fun s _ ↦
    (fq_require _).bind_pure fun _ _ ↦ trivial
def treeOps (N:ℕ):List Op :=
  List.replicate 4 .rd ++ ((.rd :: .smp :: List.replicate (N - 1) .smp) ++ (List.replicate 8 .rd ++
    ([.rd,.smp] ++ (List.replicate 21 .rd ++ (headOps (N + 1) ++ endOps)))))
theorem fq_treeProg (N:ℕ) (hN:1≤N):FollowsQ (fun _ ↦ True) (treeProg (N + 1)) (treeOps N):=by
  unfold treeProg
  rw [show N + 1 - 2=N - 1 by omega]
  exact (fq_kReads 4).bind fun _ _ ↦ (fq_gPoint _ (N - 1)).bind fun ρ hρ ↦
    (fq_e2Reads 8).bind fun _ _ ↦ (fq_e2Sample _).bind fun u _ ↦ (fq_e2Reads 21).bind fun _ _ ↦
      (fq_kHead6 (N + 1) (u :: ρ) _ (by simp only [List.length_cons]; omega)).bind fun hd _ ↦
        (fq_treeEnd6 (N + 1) hd.claim).bind_pure fun _ _ ↦ trivial
theorem opsOf_cons' (L:List Lvm6.V.Lev) (it:Lvm6.V.Item) (s:List Lvm6.V.Item) :
    opsOf L (it :: s)=PO.item L it ++ opsOf L s:=rfl
theorem item_E (L:List Lvm6.V.Lev) (k:ℕ):PO.item L (.E k)=List.replicate k .rd:=po_rep_rd 16 k
theorem item_K (L:List Lvm6.V.Lev) (k:ℕ):PO.item L (.K k)=List.replicate k .rd:=po_rep_rd 8 k
theorem item_G (L:List Lvm6.V.Lev) (g:ℕ):PO.item L (.G g)=[.rd,.smp]:=rfl
theorem item_D (L:List Lvm6.V.Lev) (k:ℕ):PO.item L (.D k)=List.replicate k .smp :=
  po_rep_draw _ _ k
theorem opsOf_rep (L:List Lvm6.V.Lev) (l:List Lvm6.V.Item) :
    ∀ n,opsOf L (Lvm6.rep n l)=(List.replicate n (opsOf L l)).flatten
  | 0 => rfl
  | n + 1 => by
    show opsOf L (l ++ Lvm6.rep n l)=opsOf L l ++ (List.replicate n (opsOf L l)).flatten
    rw [opsOf_append,opsOf_rep L l n]
theorem treePart_ops (sh:Lvm6.Shape) (h:TreeShapeOK sh) :
    opsOf sh.levs sh.treePart=treeOps sh.logN:=by
  obtain ⟨hκ,hl,hp,ht,hr⟩:=h
  simp only [Lvm6.Shape.treePart,Lvm6.Shape.keccakCoreTape,Lvm6.Shape.layerTape,hκ,hl,hp,ht,hr,
    Lvm6.rnd,opsOf_append,opsOf_rep,opsOf_cons',opsOf_nil,item_E,item_K,item_G,item_D,
    treeOps,headOps,endOps,layerOps,scOps,prOps,↓reduceIte,List.replicate_one,
    List.append_assoc,List.cons_append,List.nil_append,List.append_nil]
theorem treeProgS6_follows (sh:Lvm6.Shape) (x:Lvm6.Hdr) :
    Follows (treeProgS6 sh x) (opsOf sh.levs sh.treePart):=by
  unfold treeProgS6
  split_ifs with h1 h2
  · rw [treePart_ops sh h1]
    exact ((fq_treeProg sh.logN (by omega)).bind_pure (R:=fun _ ↦ True) fun _ _ ↦ trivial).follows
  · trivial
  · trivial
theorem phases6_tree_follows
    (typed:Lvm6.Shape→Lvm6.Hdr→VerifierProgram (List StackClaim6))
    (ring:Lvm6.Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6)
    (whir:Lvm6.Shape→StackClaim6→VerifierProgram Bool) (sh:Lvm6.Shape) (x:Lvm6.Hdr) :
    Follows ((phases6 typed ring whir).tree sh x) (opsOf sh.levs sh.treePart) :=
  treeProgS6_follows sh x
end Lvm6.K
end

-- Lvm6SpPhase.lean
section
set_option autoImplicit false
namespace Lvm6.SP
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)
open Finset
def spOf (q:Stack) (x:ℕ):K:=q (x + 2 ^ 21)
def yOf (q:Stack) (l x:ℕ):K:=q (x + 2 ^ 12 * (736 + l))
def mOf (q:Stack) (x l:ℕ):K:=q (17 * x + l + 2 ^ 16 * 45)
def xOf (q:Stack) (i l:ℕ):K:=q (i + 2 ^ 10 * (2848 + l))
theorem placements_place17 (q:Stack) :
    (∀ x,spOf q x=q (x + place17.spOff)) ∧
      (∀ l x,spOf q (x + 2 ^ 12 * l)=q (x + 2 ^ place17.yLog * (place17.spIdx + l))) ∧
      (∀ l x,yOf q l x=q (x + 2 ^ place17.yLog * (place17.yIdx + l))) ∧
      (∀ x l,mOf q x l=q (17 * x + l + place17.recOff)) ∧
      (∀ i l,xOf q i l=q (i + 2 ^ place17.xLog * (place17.xIdx + l))):=by
  obtain ⟨hrec,hsp,-,-,-,-,hy,hspi,hx,-⟩:=place17_offsets
  have hyl:place17.yLog=12:=rfl
  have hxl:place17.xLog=10:=rfl
  refine ⟨fun x ↦ ?_,fun l x ↦ ?_,fun l x ↦ ?_,fun x l ↦ ?_,fun i l ↦ ?_⟩
  · rw [spOf,hsp]; norm_num
  · rw [spOf,hyl,hspi]; exact congrArg q (by ring)
  · rw [yOf,hyl,hy]
  · rw [mOf,hrec]; norm_num
  · rw [xOf,hxl,hx]
def LinkRel (q:Stack):Prop :=
  Lvm.KG.SpongeLink 12 contRows6 (spOf q) (fun i l ↦ yOf q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 12 10) (mOf q) (xOf q))
def SGood6 (q:Stack):Prop :=
  KB.RegionValidB 12 (spOf q)∧Lvm.KG.OutRel 12 25 (spOf q) (yOf q)∧LinkRel q
theorem contRowsP_bounds (pl:Place) (hB:pl.B≤2 ^ 12) (hK₁:pl.K₁ + 32≤2 ^ 12)
    (hK₂:pl.K₂ + 32≤2 ^ 12) : ∀ i∈contRowsP pl,1≤ i∧i < 2 ^ 12:=by
  intro i hi
  simp only [contRowsP,List.mem_append,List.mem_map,List.mem_range] at hi
  rcases hi with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | ⟨a,ha,rfl⟩ <;> omega
theorem contRowsP_nodup (pl:Place) (h₁:pl.B≤pl.K₁ + 1) (h₂:pl.K₁ + 31≤pl.K₂) :
    (contRowsP pl).Nodup:=by
  have h1:((List.range (pl.B - 1)).map (· + 1)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h2:((List.range 31).map (pl.K₁ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have h3:((List.range 31).map (pl.K₂ + 1 + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  unfold contRowsP
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1,h2,?_⟩,h3,?_⟩
  · intro a ha b hb
    simp only [List.mem_map,List.mem_range] at ha hb
    obtain ⟨x,hx,rfl⟩:=ha
    obtain ⟨y,hy,rfl⟩:=hb
    omega
  · intro a ha b hb
    simp only [List.mem_append,List.mem_map,List.mem_range] at ha hb
    obtain ⟨y,hy,rfl⟩:=hb
    rcases ha with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩ <;> omega
theorem contRows6_bounds : ∀ i∈contRows6,1≤ i∧i < 2 ^ 12:=by
  rw [contRows6_eq]
  exact contRowsP_bounds place17 (by decide) (by decide) (by decide)
theorem contRows6_nodup:contRows6.Nodup:=by
  rw [contRows6_eq]
  exact contRowsP_nodup place17 (by decide) (by decide)
theorem stepMleF_eq (w:ℕ) (pt:List E2) (f:ℕ→K):stepMleF w pt f=stepMleK w pt f:=rfl
theorem eqPtN {m:ℕ} {p:List E2} (hp:p.length=m) (x:ℕ):eqPt p (boolPt m x)=eqAtF p x:=by
  have e:=K.eqPt_boolPt p x
  rwa [hp] at e
theorem stepMleN {m:ℕ} {p:List E2} (hp:p.length=m) (q:Stack) :
    ∑ x:Fin (2 ^ m),eqPt p (boolPt m x) * algebraMap K E2 (q x)=stepMleK m p q:=by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt p (boolPt m x) * algebraMap K E2 (q x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqPtN hp]
theorem pt_holds {m:ℕ} {p:List E2} (hp:p.length=m) {v:E2} {q:Stack}
    (hH:StackClaim6.Holds m (fun pt ↦ eqPt p pt,v) q):stepMleK m p q=v:=by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH,stepMleN hp]
theorem sum_holds {m:ℕ} {ι:Type} (s:Finset ι) (a:ι→E2) (p:ι→List E2)
    (hp : ∀ i∈s,(p i).length=m) {v:E2} {q:Stack}
    (hH:StackClaim6.Holds m (fun pt ↦ ∑ i∈s,a i * eqPt (p i) pt,v) q) :
    ∑ i∈s,a i * stepMleK m (p i) q=v:=by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← stepMleN (hp i hi),Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring
theorem sum_block {h k o:ℕ} {a:List E2} (ha:a.length=h) (ho:o < 2 ^ k) (G:ℕ→E2) :
    ∑ n∈range (2 ^ (h + k)),eqAtF (a ++ bitsF o k) n * G n =
      ∑ x∈range (2 ^ h),eqAtF a x * G (x + 2 ^ h * o):=by
  have e:=col_splitF (s:=(bitsF o k:List E2)) ha G
  rw [bitsF_length] at e
  rw [e]
  exact sum_eqAtF_bitsF ho (fun o ↦ ∑ x∈range (2 ^ h),eqAtF a x * G (x + 2 ^ h * o))
theorem blockN {m h k o:ℕ} {a:List E2} (ha:a.length=h) (hk:h + k=m) (ho:o < 2 ^ k)
    (q:ℕ→K):stepMleK m (a ++ bitsF o k) q=stepMleK h a (fun x ↦ q (x + 2 ^ h * o)):=by
  unfold stepMleK
  rw [← hk]
  exact sum_block ha ho (fun n ↦ kF (q n))
theorem stepMleK_bits {m w:ℕ} (hw:w < 2 ^ m) (q:ℕ→K) :
    stepMleK m (bitsF w m:List E2) q=kF (q w):=by
  unfold stepMleK
  exact sum_eqAtF_bitsF hw (fun n ↦ kF (q n))
theorem ksSplit_eq:Lvm.KG.ksSplitN 12 10=3072:=by
  unfold Lvm.KG.ksSplitN; norm_num
theorem claims_of_holds {o:K.SpOut} (hs:KB.SpongeShapeB 12 o) {lk:LinkOut}
    (hρ:lk.2.1.1.length=12) {q:Stack} (hH:(spS o lk).Holds 22 q) :
    KsClaimsE2 12 10 (spOf q) (fun x l ↦ yOf q l x) (mOf q) (xOf q) (lk.1.drop 12) lk.2.1.1
        lk.2.2∧KB.SpongeClaimsB 12 25 (spOf q) (yOf q) o:=by
  obtain ⟨hr,-,-,-,hϱ,-,hpt,hsl⟩:=hs
  have hC : ∀ c∈(spS o lk).claims,c.Holds 22 q:=hH.2
  have hmem : ∀ c∈[cY lk,cIn lk,cM lk,cX lk],c∈(spS o lk).claims:=fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,fun i hi ↦ ?_⟩,fun l hl ↦ ?_⟩
  · have h:=sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (736 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cY lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl':=Finset.mem_range.1 hl
    rw [blockN (m:=22) hρ rfl (by norm_num; omega),stepMleF_eq]
    rfl
  · have h:=sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (512 + l) 10) (fun l _ ↦ by simp [hρ])
      (hC (cIn lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl':=Finset.mem_range.1 hl
    rw [blockN (m:=22) hρ rfl (by norm_num; omega),stepMleF_eq]
    congr 2
    funext x
    unfold spOf
    congr 1
    ring
  · have h:=sum_holds (range 17 ×ˢ range 3072)
      (fun i ↦ eqAtF (lk.1.drop 12) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 2 ^ 16 * 45) 22) (fun i _ ↦ by simp)
      (hC (cM lk) (hmem _ (by simp)))
    rw [← h,Finset.sum_product,ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl':=Finset.mem_range.1 hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx':=Finset.mem_range.1 hx
    rw [stepMleK_bits (by norm_num; omega)]
    unfold mOf
    ring
  · have h:=sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 12) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (2848 + l) 12) (fun l _ ↦ by simp [hρ])
      (hC (cX lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl':=Finset.mem_range.1 hl
    rw [blockN (m:=22) (by simp [hρ]) rfl (by norm_num; omega),stepMleF_eq]
    rfl
  · simp [hr,hϱ]
  · have h:=pt_holds (p:=o.1 ++ o.2.2.1.ϱm ++ bitsF 2 2) (by simp [hr,hϱ])
      (hC _ List.mem_cons_self)
    rw [blockN (m:=22) (h:=20) (by simp [hr,hϱ]) rfl (by norm_num)] at h
    rw [show 2 ^ 20 * 2=2 ^ 21 by norm_num] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1:=hH.1 ⟨i,hi⟩
    simp only [spS] at h1
    rw [← h1,Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 2 2) (boolPt 22 x) * bitE (q x) i)]
    have hlen:(o.2.2.2.pt ++ bitsF 2 2:List E2).length=22:=by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num:2 < 2 ^ 2) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [show 2 ^ 20 * 2=2 ^ 21 by norm_num,K.bitE_eq]; rfl
  · have h:=pt_holds (p:=o.1 ++ bitsF (736 + l) 10) (by simp [hr])
      (hC _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨l,List.mem_range.2 hl,rfl⟩))))
    rw [blockN (m:=22) hr rfl (by norm_num; omega)] at h
    exact h
variable {β:Type} [Finite β] {C:List Ev→Set β}
open Classical in
noncomputable def bodySpec (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (stk:β→Stack)
    (R:β→Prop) :
    Spec spongeBody (Doomed C (fun q ↦ SGood6 (stk q)∧R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q)∧R q) hist) εS 0 0 :=
  ((KB.spongeSpecMulti 12 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf (stk q))
      (fun q ↦ yOf (stk q)) (fun q ↦ LinkRel (stk q)∧R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1,h2,h3,hR⟩ ↦ ⟨⟨h1,h2,h3⟩,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs:KB.SpongeShapeB 12 o then
    ((ksLinkSpecE2 hst hcard 12 10 (by norm_num) contRows6 contRows6_nodup contRows6_bounds
        (fun q ↦ spOf (stk q)) (fun q x l ↦ yOf (stk q) l x) (fun q ↦ mOf (stk q))
        (fun q ↦ xOf (stk q)) (fun q ↦ KB.SpongeClaimsB 12 25 (spOf (stk q)) (yOf (stk q)) o∧R q)
        (T:=0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl,hc,hR⟩ ↦ ⟨hc,hl,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post:=fun out hist ↦ Doomed C (fun q ↦ out.Holds 22 (stk q)∧R q) hist)
        (spS o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH,hR⟩ ↦
        ⟨(claims_of_holds hs hd.1 hH).1,(claims_of_holds hs hd.1 hH).2,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
theorem spongeSpecS6:Stmt.spongeSpec6 spongePhase6 (fun _ q ↦ SGood6 q):=by
  intro sh x
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨bodySpec hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩
theorem spongePart_P17:P17.spongePart=KB.spItemsB 12 ++ QK.linkItems 12:=QK.spItemsB_P17.symm
theorem spongeBody_follows (L:List V.Lev) :
    Follows spongeBody (opsOf L (KB.spItemsB 12 ++ QK.linkItems 12)):=by
  rw [opsOf_append,← List.append_nil (opsOf L (QK.linkItems 12))]
  exact Follows.bind' (KB.spCaller6Multi_follows L 12 (by norm_num)) fun _ ↦
    Follows.bind' (QK.ksLink_follows L 12 10 contRows6) fun _ ↦ rfl
theorem spongePhase6_follows (sh:Shape) (x:Hdr) :
    Follows (spongePhase6 sh x) (opsOf sh.levs sh.spongePart):=by
  unfold spongePhase6
  split_ifs with hs
  · rw [hs.2,spongePart_P17]
    exact spongeBody_follows sh.levs
  · trivial
theorem spongePhase6_noCommit (sh:Shape) (x:Hdr):Stmt.noCommit (spongePhase6 sh x):=by
  unfold spongePhase6
  split_ifs
  · refine QK.nc_of_follows (spongeBody_follows []) (QK.ops_nocap [] _ ?_)
    refine QK.allS_append ?_ ?_
    · rw [KB.spItemsB_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS,QK.simpleB]) _)
        (QK.allS_append (by simp [QK.AllS,QK.simpleB])
          (QK.allS_append (KB.allS_headB 12) (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _)
            (by simp [QK.AllS,QK.simpleB]))))
    · rw [QK.linkItems_eq]
      exact QK.allS_append (QK.allS_rep (by simp [QK.AllS,QK.simpleB]) _)
        (QK.allS_append (QK.allS_rep (QK.allS_rnd 2 2) _) (by simp [QK.AllS,QK.simpleB]))
  · intro _ _ hl
    exact VerifierProgram.NoCommit.reach_commits (show VerifierProgram.NoCommit VerifierProgram.fail from trivial) hl
theorem phases6_sponge_follows
    (typed:Shape→Hdr→VerifierProgram (List StackClaim6))
    (ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6)
    (whir:Shape→StackClaim6→VerifierProgram Bool) (sh:Shape) (x:Hdr) :
    Follows ((phases6 typed ring whir).sponge sh x) (opsOf sh.levs sh.spongePart) :=
  spongePhase6_follows sh x
theorem phases6_sponge_spec
    (typed:Shape→Hdr→VerifierProgram (List StackClaim6))
    (ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6)
    (whir:Shape→StackClaim6→VerifierProgram Bool) :
    Stmt.spongeSpec6 (phases6 typed ring whir).sponge (fun _ q ↦ SGood6 q) ∧
      ∀ sh x,Stmt.noCommit ((phases6 typed ring whir).sponge sh x) :=
  ⟨spongeSpecS6,spongePhase6_noCommit⟩
theorem phases6_follows {typed:Shape→Hdr→VerifierProgram (List StackClaim6)}
    {ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6}
    {whir:Shape→StackClaim6→VerifierProgram Bool} {sh:Shape}
    (hty : ∀ x,Follows (typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)))
    (hr : ∀ sl st,Follows (ring sh sl st) (opsOf sh.levs sh.ringPart))
    (hw : ∀ cl,Follows (whir sh cl) (opsOf sh.levs sh.openPart)) :
    PhasesFollow (phases6 typed ring whir) sh :=
  ⟨commit6_follows sh,treeProgS6_follows sh,spongePhase6_follows sh,hty,hr,hw⟩
theorem phases6_specs {typed:Shape→Hdr→VerifierProgram (List StackClaim6)}
    {ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6}
    {whir:Shape→StackClaim6→VerifierProgram Bool} {I:Shape→OpeningIface}
    {TGood:Hdr→Stack→Prop}
    (hc:Stmt.commitSpec6 I commit6) (hty:Stmt.typedSpecE typed TGood)
    (hr:Stmt.ringSpec6 ring) (ho:Stmt.openSpec6 I whir) (hL : ∀ sh,(I sh).L₀≤sh.L₀)
    (ncT : ∀ sh x,Stmt.noCommit (typed sh x)) (ncR : ∀ sh sl st,Stmt.noCommit (ring sh sl st))
    (maT:Stmt.typedMA typed) :
    PhaseSpecs (phases6 typed ring whir) I (fun _ q ↦ SGood6 q) TGood :=
  ⟨hc,treeSpecS6,spongeSpecS6,hty,hr,ho,hL,treeProgS6_noCommit,spongePhase6_noCommit,
    ncT,ncR,commit6_ma,treeProgS6_ma,spongePhase6_ma,maT⟩
end Lvm6.SP
end
