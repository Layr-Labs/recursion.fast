import Lvm6VDrive
import LvmVEqCodec
import LvmReplayBase
import RecursionFast.Library.Oracle
import Lvm6VS1Drv

-- Lvm6VEq.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def NV.val (π:ByteArray):NV→Val
  | .rd o w => .e (eOfBytes (((bl π).drop o).take w))
  | .draw a => .c (chalOf a)
  | .cap ht w => .cap ht w
  | .rows i ps wd oc lb os => .rows i ps (os.map fun o => padRowOf kOfBytes wd oc (((bl π).drop o).take lb))
section Sim
variable (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool) (π:ByteArray)
def capsV (cs:List (Nat × Nat × Nat)):List CapI :=
  cs.map fun c => (scheme6V sh vk dec).capI c.2.1 c.2.2 ((bl π).drop c.1)
def specAt (ns:NS) (p:VerifierProgram Bool):OProg Bool :=
  (scheme6V sh vk dec).runW ns.nr p ns.st (bl ns.buf) (capsV sh vk dec π ns.caps) ((bl π).drop ns.off)
def WOk (w:List Nat) (ns:NS):Prop :=
  ∀ j (hj:j < w.length),(scheme6V sh vk dec).rw (ns.nr + j)=w[j]
def Hk (w:List Nat) (kN:NS→OProg Bool) (ks:Kt):Prop :=
  ∀ ns,WOk sh vk dec w ns→kN ns=specAt sh vk dec π ns (ks ns.ps (ns.acc.map (NV.val π)))
def Sim (wf:List Nat) (nf:NStep) (f:St):Prop :=
  ∀ w kN ks,Hk sh vk dec π w kN ks → ∀ ns,WOk sh vk dec (wf ++ w) ns →
    nf ns kN=specAt sh vk dec π ns (f ns.ps (ns.acc.map (NV.val π)) ks)
theorem Sim.congr {wf wf':List Nat} {nf:NStep} {f:St} (h:wf=wf') (hs:Sim sh vk dec π wf nf f) :
    Sim sh vk dec π wf' nf f:=h ▸ hs
theorem WOk.same {w:List Nat} {ns ns':NS} (h:WOk sh vk dec w ns) (hn:ns'.nr=ns.nr) :
    WOk sh vk dec w ns':=fun j hj => by rw [hn]; exact h j hj
theorem WOk.drop {a w:List Nat} {ns ns':NS} (h:WOk sh vk dec (a ++ w) ns) (hn:ns'.nr=ns.nr + a.length) :
    WOk sh vk dec w ns':=fun j hj => by
  have:=h (a.length + j) (by simp; omega)
  rw [hn,Nat.add_assoc,this,List.getElem_append_right (by omega)]
  simp
theorem sim_skip:Sim sh vk dec π [] (PN π sh.levs).skip PS.skip:=fun _ _ _ hH ns hw => hH ns hw
theorem sim_seq {wf wg:List Nat} {nf ng:NStep} {f g:St} (hf:Sim sh vk dec π wf nf f)
    (hg:Sim sh vk dec π wg ng g):Sim sh vk dec π (wf ++ wg) ((PN π sh.levs).seq nf ng) (PS.seq f g) :=
  fun w kN ks hH ns hw =>
    hf (wg ++ w) (fun ns' => ng ns' kN) (fun ps acc => g ps acc ks) (fun ns' hw' => hg w kN ks hH ns' hw') ns
      (by rwa [List.append_assoc] at hw)
theorem sim_reset:Sim sh vk dec π [] (PN π sh.levs).reset PS.reset:=fun _ _ _ hH ns hw => hH _ hw
theorem bl_toQ (l:List UInt8):bl (toQ l)=l:=rfl
theorem length_drop_bl (o:Nat):((bl π).drop o).length=π.size - o:=by
  rw [List.length_drop,← size_bl]
theorem bl_extract' {o w:Nat}:bl (π.extract o (o + w))=((bl π).drop o).take w:=by
  rw [bl_extract,Nat.add_sub_cancel_left]
theorem extract_toQ (o w:Nat):π.extract o (o + w)=toQ (((bl π).drop o).take w) :=
  ba_ext (by rw [bl_extract',bl_toQ])
theorem sim_rd (w:Nat):Sim sh vk dec π [w] ((PN π sh.levs).rd w) (PS.rd w):=by
  intro wr kN ks hH ns hw
  simp only [PN,PS,specAt,Scheme.runW]
  have hrw:(scheme6V sh vk dec).rw ns.nr=w:=by simpa using hw 0 (by simp)
  rw [hrw,length_drop_bl]
  by_cases h:π.size - ns.off < w
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,hH]
    · simp only [specAt,bl_append,bl_extract',List.drop_drop,List.map_cons,NV.val] <;> rfl
    · exact WOk.drop sh vk dec (a:=[w]) hw rfl
theorem sim_draw (chk:Nat→Bool) (upd:List Nat→Nat→List Nat) :
    Sim sh vk dec π [] ((PN π sh.levs).draw chk upd) (PS.draw chk upd):=by
  intro wr kN ks hH ns hw
  simp only [PN,PS,specAt,Scheme.runW]
  rw [size_bl]
  by_cases h:32 + (bl ns.buf).length≤queryCap
  · rw [if_pos h,if_pos h]
    have hq:Lvm.digestBytes ns.st ++ ns.buf=toQ (ns.st.toList ++ bl ns.buf) :=
      ba_ext (by rw [bl_append,bl_digestBytes,bl_toQ])
    rw [hq]
    congr 1
    funext a
    have hN:LeanVM.Protocol.Verifier.eToNat ((scheme6V sh vk dec).chal a)=Lvm.answerBits a :=
      (Lvm.VEq.answerBits_eq a).symm
    rw [hN]
    by_cases hc:chk (Lvm.answerBits a)=true
    · simp only [hc,if_true]
      rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl
    · simp only [hc]
      rfl
  · rw [if_neg h,if_neg h]
theorem sim_cap (ht w:Nat):Sim sh vk dec π [] ((PN π sh.levs).cap ht w) (PS.cap ht w):=by
  intro wr kN ks hH ns hw
  simp only [PN,PS,specAt,Scheme.runW]
  have hcb:(scheme6V sh vk dec).capBytes ht w=32 * 2 ^ capOfL sh.levs ht w:=rfl
  rw [hcb,length_drop_bl]
  have hp:=Nat.two_pow_pos (capOfL sh.levs ht w)
  by_cases h:π.size < ns.off + 32 * 2 ^ capOfL sh.levs ht w
  · rw [if_pos h,if_pos (by omega)]
  · rw [if_neg h,if_neg (by omega),hH]
    · simp only [specAt,bl_append,bl_extract',List.drop_drop,capsV,List.map_append,List.map_cons,
        List.map_nil,NV.val]
    · exact WOk.same sh vk dec hw rfl
theorem capHit_iff (co ht w p:Nat) (top:Digest) :
    ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).cap[p % 2 ^ ht / 2 ^ (ht - capOfL sh.levs ht w)]? =
      some top↔capHit π co ht (capOfL sh.levs ht w) p top=true:=by
  simp only [capHit,Bool.and_eq_true,decide_eq_true_eq]
  have hcap:((scheme6V sh vk dec).capI ht w ((bl π).drop co)).cap =
      digestsOf (((bl π).drop co).take (32 * 2 ^ capOfL sh.levs ht w)) (2 ^ capOfL sh.levs ht w):=rfl
  rw [hcap,digestsOf]
  generalize capOfL sh.levs ht w=lv
  generalize p % 2 ^ ht / 2 ^ (ht - lv)=idx
  by_cases hi:idx < 2 ^ lv
  · have hd:dg ((((bl π).drop co).take (32 * 2 ^ lv)).drop (32 * idx))=Lvm.digestAt π (co + 32 * idx):=by
      apply Vector.ext
      intro i hi32
      simp only [dg,Lvm.digestAt,Vector.getElem_ofFn]
      rw [get!_bl,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_take,
        if_pos (by omega),List.getElem?_drop,Nat.add_assoc]
    rw [List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.some.injEq,hd]
    exact ⟨fun h => ⟨hi,h⟩,fun h => h.2⟩
  · rw [List.getElem?_eq_none (by simp only [List.length_map,List.length_range]; omega)]
    exact ⟨fun h => absurd h (by simp),fun h => absurd h.1 hi⟩
theorem climb_eq : ∀ (m:Nat) (d:Digest) (q off:Nat) (g:Option (Digest × Bytes)→OProg Bool),
    g none = .ret false →
    (Scheme.climb m d q ((bl π).drop off)).bind g =
      climbN π m d q off fun top off' => g (some (top,(bl π).drop off')):=by
  intro m
  induction m with
  | zero => intro d q off g _; rfl
  | succ m ih =>
    intro d q off g hg
    simp only [Scheme.climb,climbN]
    rw [length_drop_bl]
    by_cases h:π.size < off + 32
    · rw [if_pos (by omega),if_pos h]
      exact hg
    · rw [if_neg (by omega),if_neg h]
      have hq:pathQuery d (dg ((bl π).drop off)) (q % 2) =
          (if q % 2=0 then Lvm.digestBytes (Multiproof.TruncatedMerkle.trimDigest d) ++ π.extract off (off + 32)
            else π.extract off (off + 32) ++ Lvm.digestBytes (Multiproof.TruncatedMerkle.trimDigest d)):=by
        apply ba_ext
        have b:(dg ((bl π).drop off)).toList=((bl π).drop off).take 32:=by
          apply List.ext_getElem
          · rw [Vector.length_toList,List.length_take,length_drop_bl]
            omega
          · intro i hi hj
            simp only [Vector.getElem_toList,dg,Vector.getElem_ofFn,List.getElem_take]
            rw [List.getD_eq_getElem]
        by_cases w:q % 2=0 <;>
          simp only [pathQuery,w,ite_true,ite_false,bl_toQ,bl_append,bl_digestBytes,bl_extract',b]
      simp only [OProg.bind]
      rw [hq]
      refine congrArg (OProg.query _) (funext fun d' => ?_)
      rw [List.drop_drop]
      exact ih d' (q / 2) (off + 32) g hg
theorem openAll_eq (co ht w:Nat) :
    ∀ (ps:List Nat) (off:Nat) (g:Option (List (List K) × Bytes)→OProg Bool) (kN:Nat→List Nat→OProg Bool),
    g none = .ret false →
    (∀ off' os,kN off' os=g (some (os.map fun o => padRowOf kOfBytes w (occL sh.levs ht w)
        (((bl π).drop o).take (8 * min (occL sh.levs ht w) w)),(bl π).drop off'))) →
    ((scheme6V sh vk dec).openAll ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) ps ((bl π).drop off)).bind g =
      openN π co ht (capOfL sh.levs ht w) (8 * min (occL sh.levs ht w) w) ps off kN:=by
  intro ps
  induction ps with
  | nil =>
    intro off g kN _ hk
    show _=kN off []
    rw [hk]
    rfl
  | cons p ps ih =>
    intro off g kN hg hk
    simp only [Scheme.openAll,openN]
    rw [OProg.bind_assoc]
    simp only [Scheme.openOne]
    have hlb:(scheme6V sh vk dec).lb ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) =
        8 * min (occL sh.levs ht w) w:=rfl
    rw [hlb,length_drop_bl]
    by_cases h:π.size - off < 8 * min (occL sh.levs ht w) w
    · rw [if_pos h,if_pos h]
      exact hg
    · rw [if_neg h,if_neg h,← extract_toQ]
      simp only [OProg.bind]
      refine congrArg (OProg.query _) (funext fun d₀ => ?_)
      rw [OProg.bind_assoc,List.drop_drop]
      have hci:((scheme6V sh vk dec).capI ht w ((bl π).drop co)).ht=ht:=rfl
      have hcl:((scheme6V sh vk dec).capI ht w ((bl π).drop co)).lv=capOfL sh.levs ht w:=rfl
      rw [hci,hcl]
      refine (climb_eq π _ d₀ _ _ _ hg).trans ?_
      refine congrArg (climbN π (ht - capOfL sh.levs ht w) d₀ (p % 2 ^ ht) (off + 8 * min (occL sh.levs ht w) w))
        (funext fun top => funext fun off' => ?_)
      simp only [OProg.bind]
      by_cases hc:capHit π co ht (capOfL sh.levs ht w) p top=true
      · rw [if_pos ((capHit_iff sh vk dec π co ht w p top).mpr hc),if_pos hc]
        simp only
        rw [OProg.bind_assoc]
        refine ih off' _ _ hg ?_
        intro off'' os
        rw [hk]
        rfl
      · rw [if_neg (fun h' => hc ((capHit_iff sh vk dec π co ht w p top).mp h')),if_neg hc]
        exact hg
theorem sim_open (i:Nat):Sim sh vk dec π [] ((PN π sh.levs).opn i) (PS.opn i):=by
  intro wr kN ks hH ns hw
  simp only [PN,PS,specAt,Scheme.runW,capsV,List.getElem?_map]
  rcases hc:ns.caps[i]? with _ | ⟨co,ht,w⟩
  · rfl
  · simp only [Option.map_some]
    refine (openAll_eq sh vk dec π co ht w ns.ps ns.off _ _ rfl ?_).symm
    intro off' os
    rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl
theorem sim_rep {wf:List Nat} {nf:NStep} {f:St} (hf:Sim sh vk dec π wf nf f) :
    ∀ m,Sim sh vk dec π (List.replicate m wf).flatten ((PN π sh.levs).rep nf m) (PS.rep f m)
  | 0 => sim_skip sh vk dec π
  | m + 1 => sim_seq sh vk dec π hf (sim_rep hf m)
theorem sim_posRest (ht:Nat) :
    ∀ cs,Sim sh vk dec π [] ((PN π sh.levs).posRest ht cs) (PS.posRest ht cs)
  | [] => sim_skip sh vk dec π
  | _ :: cs => sim_seq sh vk dec π (sim_draw sh vk dec π _ _) (sim_posRest ht cs)
theorem sim_item (it:Item) :
    Sim sh vk dec π (widthsI it) ((PN π sh.levs).item sh.levs it) (PS.item sh.levs it):=by
  cases it with
  | E k => exact sim_rep sh vk dec π (sim_rd sh vk dec π 16) _
  | K k => exact sim_rep sh vk dec π (sim_rd sh vk dec π 8) _
  | cap i => exact sim_cap sh vk dec π _ _
  | G g => exact sim_seq sh vk dec π (sim_rd sh vk dec π 8) (sim_draw sh vk dec π _ _)
  | D k => exact Sim.congr sh vk dec π (by simp [widthsI]) (sim_rep sh vk dec π (sim_draw sh vk dec π _ _) k)
  | B => exact sim_draw sh vk dec π _ _
  | pos i g =>
    exact sim_seq sh vk dec π (sim_reset sh vk dec π) (sim_seq sh vk dec π (sim_rd sh vk dec π 8)
      (sim_seq sh vk dec π (sim_draw sh vk dec π _ _) (sim_posRest sh vk dec π _ _)))
  | «open» i => exact sim_open sh vk dec π i
theorem sim_walk : ∀ s,Sim sh vk dec π (widths s) (driveN π sh.levs s) (PS.walk sh.levs s)
  | [] => sim_skip sh vk dec π
  | it :: s => sim_seq sh vk dec π (sim_item sh vk dec π it) (sim_walk s)
end Sim
theorem isEmpty_drop_bl (π:ByteArray) (o:Nat):((bl π).drop o).isEmpty=decide (π.size≤o):=by
  rw [Bool.eq_iff_iff,List.isEmpty_iff,List.drop_eq_nil_iff,← size_bl,decide_eq_true_iff]
theorem VS6_eq (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool) (F:ByteArray→List NV→Bool)
    (hF : ∀ π acc,F π acc=dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (c:Digest) (π:Proof) :
    VS6 sh F vk c π=(scheme6V sh vk dec).V c π:=by
  unfold VS6 Scheme.V
  rw [show (scheme6V sh vk dec).hdr π=hdr6 sh π from rfl]
  unfold hdr6
  by_cases h:hdrLen sh≤π.size
  · rw [if_pos h,if_pos h]
    dsimp only
    have hx:π.extract 0 (hdrLen sh)=⟨((bl π).take (hdrLen sh)).toArray⟩ :=
      ba_ext (by rw [bl_extract,List.drop_zero,Nat.sub_zero]; rfl)
    have hlen:((bl π).take (hdrLen sh)).length=hdrLen sh:=by
      rw [List.length_take,← size_bl]; omega
    have henc:(enc6 ((bl π).take (hdrLen sh))).length=hdrLen sh:=hlen
    have hpre:(scheme6V sh vk dec).preOk c (π.data.toList.take (hdrLen sh)) =
        (hdrOkWith leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
          decide (32 + hdrLen sh≤queryCap)):=by
      show (hdrOkWith leafStmt nodeStmt sh.nStar vk c ⟨((bl π).take (hdrLen sh)).toArray⟩ &&
          decide (32 + (enc6 ((bl π).take (hdrLen sh))).length≤queryCap))=_
      rw [henc,leafStmtF_eq,nodeStmtF_eq,hx]
    rw [hpre]
    by_cases hok:(hdrOkWith leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh≤queryCap))=true
    · rw [if_pos hok,if_pos hok]
      refine congrArg (OProg.query q0Q) (funext fun a₀ => ?_)
      have hseed:Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh) =
          (scheme6V sh vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh)):=by
        apply ba_ext
        rw [bl_append,bl_digestBytes,hx]
        rfl
      rw [hseed]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      rw [scheme6V_atS]
      refine sim_walk sh vk dec π sh.sched [] (fun ns => .ret (F π ns.acc && decide (π.size≤ns.off)))
        (fun _ acc => .ret (dec ((bl π).take (hdrLen sh)) acc)) ?_ ⟨hdrLen sh,ByteArray.empty,st,[],[],[],0⟩ ?_
      rotate_left
      · intro j hj
        simp only [List.append_nil] at hj ⊢
        show (widths sh.sched).getD (0 + j) 8=_
        rw [Nat.zero_add,List.getD_eq_getElem _ _ hj]
      intro ns _
      show OProg.ret (F π ns.acc && decide (π.size≤ns.off)) =
        OProg.ret (dec ((bl π).take (hdrLen sh)) (ns.acc.map (NV.val π)) && ((bl π).drop ns.off).isEmpty)
      rw [hF,isEmpty_drop_bl]
    · rw [if_neg hok,if_neg hok]
  · (rw [if_neg h,if_neg h]) <;> rfl
theorem VS6_runSeq (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool) (F:ByteArray→List NV→Bool)
    (hF : ∀ π acc,F π acc=dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (c:Digest) (π:Proof)
    (tr:Trace):(VS6 sh F vk c π).runSeq tr=((scheme6V sh vk dec).V c π).runSeq tr:=by
  rw [VS6_eq sh vk dec F hF]
theorem VS6_refines (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool) (F:ByteArray→List NV→Bool)
    (hF : ∀ π acc,F π acc=dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (L:Log) (c:Digest)
    (π:Proof):(VS6 sh F vk c π).runLog L=((scheme6V sh vk dec).V c π).runLog L:=by
  rw [VS6_eq sh vk dec F hF]
end Lvm6.V
end

-- Lvm6VReplay.lean
section
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def replay:VerifierProgram Bool→List Val→Bool
  | .ret b,[] => b
  | .read k,.e x :: tr => replay (k x) tr
  | .sample k,.c c :: tr => replay (k c) tr
  | .commit ht w k,.cap ht' w' :: tr => (ht == ht' && w == w') && replay k tr
  | .query i ps k,.rows i' ps' r :: tr => (i == i' && ps == ps') && replay (k r) tr
  | _,_ => false
@[simp] theorem replay_fail (tr:List Val):replay .fail tr=false:=by cases tr <;> rfl
section RSim
variable (S:Scheme) (Lg:Log) (p0:VerifierProgram Bool)
def Res (p:VerifierProgram Bool) (acc:List Val):Prop := ∀ rest,replay p0 (acc.reverse ++ rest)=replay p rest
abbrev Acc (o:OProg Bool):Prop:=o.runLog Lg=some true
def KGood (ks:Kt):Prop :=
  ∀ ps acc p n st buf caps body,Res p0 p acc→Acc Lg (S.runW n (ks ps acc) st buf caps body) →
    Acc Lg (S.runW n p st buf caps body)
def RSim (f:St):Prop :=
  ∀ ks,KGood S Lg p0 ks → ∀ ps acc p n st buf caps body,Res p0 p acc →
    Acc Lg (S.runW n (f ps acc ks) st buf caps body)→Acc Lg (S.runW n p st buf caps body)
theorem rsim_skip:RSim S Lg p0 PS.skip:=fun _ hk => hk
theorem rsim_seq {f g:St} (hf:RSim S Lg p0 f) (hg:RSim S Lg p0 g):RSim S Lg p0 (PS.seq f g) :=
  fun ks hk => hf _ (fun ps acc p n st buf caps body hr ha => hg ks hk ps acc p n st buf caps body hr ha)
theorem rsim_reset:RSim S Lg p0 PS.reset:=fun _ hk _ acc p n st buf caps body hr ha =>
  hk [] acc p n st buf caps body hr ha
theorem res_cons {p:VerifierProgram Bool} {acc:List Val} (hr:Res p0 p acc) (v:Val) (p':VerifierProgram Bool)
    (h : ∀ rest,replay p (v :: rest)=replay p' rest):Res p0 p' (v :: acc):=fun rest => by
  rw [List.reverse_cons,List.append_assoc,List.singleton_append,hr,h]
theorem runW_fail_not (n:Nat) (st:Digest) (buf:Bytes) (caps:List CapI) (body:Bytes) :
    ¬ Acc Lg (S.runW n .fail st buf caps body):=by
  simp [Acc,Scheme.runW,OProg.runLog]
theorem rsim_rd (w:Nat):RSim S Lg p0 (PS.rd w):=by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Acc] at ha ⊢
  simp only [PS,Scheme.runW] at ha
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | read k =>
      simp only [Scheme.runW,if_neg hlen]
      exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runW_fail_not S Lg _ _ _ _ _)
theorem rsim_draw (chk:Nat→Bool) (upd:List Nat→Nat→List Nat):RSim S Lg p0 (PS.draw chk upd):=by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Acc] at ha ⊢
  simp only [PS,Scheme.runW] at ha
  split at ha
  · rename_i hcap
    simp only [OProg.runLog] at ha
    rcases he:Lg.find? (fun e => decide (e.1=toQ (st.toList ++ buf))) with _ | e
    · rw [he] at ha; simp at ha
    · rw [he,Option.bind_some] at ha
      by_cases hc:chk (LeanVM.Protocol.Verifier.eToNat (S.chal e.2))=true
      · rw [if_pos hc] at ha
        cases p with
        | sample k =>
          simp only [Scheme.runW,if_pos hcap,OProg.runLog,he,Option.bind_some]
          exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runW_fail_not S Lg _ _ _ _ _)
      · rw [if_neg hc] at ha
        exact absurd ha (runW_fail_not S Lg _ _ _ _ _)
  · simp [OProg.runLog] at ha
theorem rsim_cap (ht w:Nat):RSim S Lg p0 (PS.cap ht w):=by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Acc] at ha ⊢
  simp only [PS,Scheme.runW] at ha
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | commit ht' w' k =>
      by_cases hs:ht'=ht∧w'=w
      · obtain ⟨rfl,rfl⟩:=hs
        simp only [Scheme.runW,if_neg hlen]
        exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
      · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha) (runW_fail_not S Lg _ _ _ _ _)
        simp only [replay,replay_fail,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
        by_cases h1:ht'=ht
        · exact Or.inl (Or.inr fun h2 => hs ⟨h1,h2⟩)
        · exact Or.inl (Or.inl h1)
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runW_fail_not S Lg _ _ _ _ _)
theorem rsim_open (i:Nat):RSim S Lg p0 (PS.opn i):=by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Acc] at ha ⊢
  simp only [PS,Scheme.runW] at ha
  rcases hci:caps[i]? with _ | ci
  · rw [hci] at ha; simp [OProg.runLog] at ha
  · rw [hci] at ha
    simp only [OProgFacts.runLog_bind] at ha
    rcases ho:(S.openAll ci ps body).runLog Lg with _ | o
    · rw [ho] at ha; simp at ha
    · rw [ho,Option.bind_some] at ha
      rcases o with _ | ⟨rows,rest⟩
      · simp [OProg.runLog] at ha
      · cases p with
        | query i' ps' k =>
          by_cases hs:i'=i∧ps'=ps
          · obtain ⟨rfl,rfl⟩:=hs
            simp only [Scheme.runW,hci,OProgFacts.runLog_bind,ho,Option.bind_some]
            exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
          · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha)
              (runW_fail_not S Lg _ _ _ _ _)
            simp only [replay,replay_fail,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
            by_cases h1:i'=i
            · exact Or.inl (Or.inr fun h2 => hs ⟨h1,h2⟩)
            · exact Or.inl (Or.inl h1)
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runW_fail_not S Lg _ _ _ _ _)
variable (L:List Lev)
theorem rsim_rep {f:St} (hf:RSim S Lg p0 f) : ∀ m,RSim S Lg p0 (PS.rep f m)
  | 0 => rsim_skip S Lg p0
  | m + 1 => rsim_seq S Lg p0 hf (rsim_rep hf m)
theorem rsim_posRest (ht:Nat) : ∀ cs,RSim S Lg p0 (PS.posRest ht cs)
  | [] => rsim_skip S Lg p0
  | _ :: cs => rsim_seq S Lg p0 (rsim_draw S Lg p0 _ _) (rsim_posRest ht cs)
theorem rsim_item (it:Item):RSim S Lg p0 (PS.item L it):=by
  cases it with
  | E k => exact rsim_rep S Lg p0 (rsim_rd S Lg p0 16) _
  | K k => exact rsim_rep S Lg p0 (rsim_rd S Lg p0 8) _
  | cap i => exact rsim_cap S Lg p0 _ _
  | G g => exact rsim_seq S Lg p0 (rsim_rd S Lg p0 8) (rsim_draw S Lg p0 _ _)
  | D k => exact rsim_rep S Lg p0 (rsim_draw S Lg p0 _ _) k
  | B => exact rsim_draw S Lg p0 _ _
  | pos i g =>
    exact rsim_seq S Lg p0 (rsim_reset S Lg p0) (rsim_seq S Lg p0 (rsim_rd S Lg p0 8)
      (rsim_seq S Lg p0 (rsim_draw S Lg p0 _ _) (rsim_posRest S Lg p0 _ _)))
  | «open» i => exact rsim_open S Lg p0 i
theorem rsim_walk : ∀ s,RSim S Lg p0 (PS.walk L s)
  | [] => rsim_skip S Lg p0
  | it :: s => rsim_seq S Lg p0 (rsim_item S Lg p0 L it) (rsim_walk s)
theorem kgood_final:KGood S Lg p0 fun _ acc => .ret (replay p0 acc.reverse):=by
  intro ps acc p n st buf caps body hr ha
  have h0:=hr []
  rw [List.append_nil] at h0
  simp only [Acc,Scheme.runW,OProg.runLog,h0,Option.some.injEq,Bool.and_eq_true] at ha ⊢
  obtain ⟨h1,h2⟩:=ha
  cases p with
  | ret b =>
    cases b
    · simp [replay] at h1
    · simp [Scheme.runW,OProg.runLog,h2]
  | _ => simp [replay] at h1
end RSim
section Congr
variable {S T:Scheme} (hrw:S.rw=T.rw) (hE:S.decE=T.decE) (hc:S.chal=T.chal)
  (hcap:S.capOf=T.capOf) (hocc:S.occ=T.occ) (hK:S.decK=T.decK)
include hrw hE hc hcap hocc hK
theorem runW_congr : ∀ (p:VerifierProgram Bool) (n:Nat) (st:Digest) (buf:Bytes) (caps:List CapI)
    (body:Bytes),S.runW n p st buf caps body=T.runW n p st buf caps body:=by
  have hcb:S.capBytes=T.capBytes:=by funext ht w; simp only [Scheme.capBytes,hcap]
  have hci:S.capI=T.capI:=by funext ht w b; simp only [Scheme.capI,Scheme.capBytes,hcap]
  have hoa' : ∀ ci ps body,S.openAll ci ps body=T.openAll ci ps body:=by
    intro ci ps
    induction ps with
    | nil => intro; rfl
    | cons p ps ih =>
      intro body
      simp only [Scheme.openAll,Scheme.openOne,Scheme.lb,Scheme.padRow,hocc,hK,ih]
      rfl
  have hoa:S.openAll=T.openAll:=by funext ci ps body; exact hoa' ci ps body
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body
    simp only [Scheme.runW,hrw,hE]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro n st buf caps body
    simp only [Scheme.runW,hc]
    split_ifs
    · exact congrArg (OProg.query _) (funext fun a => ih _ _ _ _ _ _)
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body
    simp only [Scheme.runW,hcb,hci]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro n st buf caps body
    simp only [Scheme.runW,hoa]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only
      congr 1
      funext o
      rcases o with _ | ⟨rows,rest⟩
      · rfl
      · exact ih rows _ _ _ _ _
end Congr
def schemeP (sh:VShape) (vk:Digest) (prog:List UInt8→VerifierProgram Bool):Scheme :=
  { scheme6V sh vk (fun x acc => replay (prog x) acc.reverse) with P:=prog }
theorem schemeP_atS (sh:VShape) (vk:Digest) (prog:List UInt8→VerifierProgram Bool) (x:List UInt8) :
    (schemeP sh vk prog).atS x=schemeP sh vk prog:=Scheme.atS_eq _ rfl x
theorem replay_refines (sh:VShape) (vk:Digest) (prog:List UInt8→VerifierProgram Bool) (Lg:Log)
    (c:Digest) (π:Proof)
    (h:((scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).V c π).runLog Lg=some true) :
    ((schemeP sh vk prog).V c π).runLog Lg=some true:=by
  rw [Scheme.runLog_V] at h ⊢
  have hhdr:(schemeP sh vk prog).hdr π=(scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π:=rfl
  rw [hhdr]
  rcases hx:(scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π with _ | ⟨x,body⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h
    simp only at h ⊢
    have hpre:(schemeP sh vk prog).preOk c x =
        (scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).preOk c x:=rfl
    rw [hpre]
    split at h
    · rename_i hok
      rw [if_pos hok]
      rcases h0:Lg.find? (fun e => decide (e.1=toQ (scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).q0))
        with _ | e₀
      · rw [h0] at h; simp at h
      · rw [h0,Option.bind_some] at h
        have h0':Lg.find? (fun e => decide (e.1=toQ (schemeP sh vk prog).q0))=some e₀:=h0
        rw [h0',Option.bind_some]
        rcases h1:Lg.find? (fun e => decide (e.1 =
            (scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)).seedQ e₀.2 x)) with _ | e₁
        · rw [h1] at h; simp at h
        · rw [h1,Option.bind_some] at h
          have h1':Lg.find? (fun e => decide (e.1=(schemeP sh vk prog).seedQ e₀.2 x))=some e₁:=h1
          rw [h1',Option.bind_some]
          erw [Scheme.atS_eq (schemeP sh vk prog) rfl]
          erw [Scheme.atS_eq (scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)) rfl] at h
          rw [← Scheme.runLog_runW] at h ⊢
          rw [runW_congr (S:=schemeP sh vk prog) (T:=scheme6V sh vk (fun x acc => replay (prog x) acc.reverse))
            rfl rfl rfl rfl rfl rfl]
          exact rsim_walk (scheme6V sh vk (fun x acc => replay (prog x) acc.reverse)) Lg (prog x) sh.levs sh.sched _
            (kgood_final _ Lg (prog x)) [] [] (prog x) _ _ [] [] body (fun _ => rfl) h
    · simp at h
def scheme6VM (m:List UInt8) (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool):Scheme :=
  { scheme6V sh vk dec with ok:=fun c x => hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩ }
def schemePM (m:List UInt8) (sh:VShape) (vk:Digest) (prog:List UInt8→VerifierProgram Bool):Scheme :=
  { scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse) with P:=prog }
theorem VS6M_eq (m:List UInt8) (sh:VShape) (vk:Digest) (dec:List UInt8→List Val→Bool)
    (F:ByteArray→List NV→Bool)
    (hF : ∀ π acc,F π acc=dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (c:Digest) (π:Proof) :
    VS6M m sh F vk c π=(scheme6VM m sh vk dec).V c π:=by
  unfold VS6M Scheme.V
  rw [show walkH π sh.levs sh.sched=driveN π sh.levs sh.sched from walkH_eq _ _ _]
  rw [show (scheme6VM m sh vk dec).hdr π=hdr6 sh π from rfl]
  unfold hdr6
  by_cases h:hdrLen sh≤π.size
  · rw [if_pos h,if_pos h]
    dsimp only
    have hx:π.extract 0 (hdrLen sh)=⟨((bl π).take (hdrLen sh)).toArray⟩ :=
      ba_ext (by rw [bl_extract,List.drop_zero,Nat.sub_zero]; rfl)
    have hlen:((bl π).take (hdrLen sh)).length=hdrLen sh:=by
      rw [List.length_take,← size_bl]; omega
    have henc:(enc6 ((bl π).take (hdrLen sh))).length=hdrLen sh:=hlen
    have hpre:(scheme6VM m sh vk dec).preOk c (π.data.toList.take (hdrLen sh)) =
        (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
          decide (32 + hdrLen sh≤queryCap)):=by
      show (hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨((bl π).take (hdrLen sh)).toArray⟩ &&
          decide (32 + (enc6 ((bl π).take (hdrLen sh))).length≤queryCap))=_
      rw [henc,leafStmtF_eq,nodeStmtF_eq,hx]
    rw [hpre]
    by_cases hok:(hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh≤queryCap))=true
    · rw [if_pos hok,if_pos hok]
      refine congrArg (OProg.query q0Q) (funext fun a₀ => ?_)
      have hseed:Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh) =
          (scheme6VM m sh vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh)):=by
        apply ba_ext
        rw [bl_append,bl_digestBytes,hx]
        rfl
      rw [hseed]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      erw [Scheme.atS_eq (scheme6VM m sh vk dec) rfl]
      rw [runW_congr (S:=scheme6VM m sh vk dec) (T:=scheme6V sh vk dec) rfl rfl rfl rfl rfl rfl]
      refine sim_walk sh vk dec π sh.sched [] (fun ns => .ret (F π ns.acc && decide (π.size≤ns.off)))
        (fun _ acc => .ret (dec ((bl π).take (hdrLen sh)) acc)) ?_ ⟨hdrLen sh,ByteArray.empty,st,[],[],[],0⟩ ?_
      rotate_left
      · intro j hj
        simp only [List.append_nil] at hj ⊢
        show (widths sh.sched).getD (0 + j) 8=_
        rw [Nat.zero_add,List.getD_eq_getElem _ _ hj]
      intro ns _
      show OProg.ret (F π ns.acc && decide (π.size≤ns.off)) =
        OProg.ret (dec ((bl π).take (hdrLen sh)) (ns.acc.map (NV.val π)) && ((bl π).drop ns.off).isEmpty)
      rw [hF,isEmpty_drop_bl]
    · rw [if_neg hok,if_neg hok]
  · rw [if_neg h,if_neg h]
theorem replay_refinesM (m:List UInt8) (sh:VShape) (vk:Digest)
    (prog:List UInt8→VerifierProgram Bool) (Lg:Log) (c:Digest) (π:Proof)
    (h:((scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).V c π).runLog Lg=some true) :
    ((schemePM m sh vk prog).V c π).runLog Lg=some true:=by
  rw [Scheme.runLog_V] at h ⊢
  have hhdr:(schemePM m sh vk prog).hdr π =
      (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π:=rfl
  rw [hhdr]
  rcases hx:(scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π with _ | ⟨x,body⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h
    simp only at h ⊢
    have hpre:(schemePM m sh vk prog).preOk c x =
        (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).preOk c x:=rfl
    rw [hpre]
    split at h
    · rename_i hok
      rw [if_pos hok]
      rcases h0:Lg.find? (fun e => decide (e.1 =
          Lvm.FS.toQ (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).q0)) with _ | e₀
      · rw [h0] at h; simp at h
      · rw [h0,Option.bind_some] at h
        have h0':Lg.find? (fun e => decide (e.1=Lvm.FS.toQ (schemePM m sh vk prog).q0))=some e₀:=h0
        rw [h0',Option.bind_some]
        rcases h1:Lg.find? (fun e => decide (e.1 =
            (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).seedQ e₀.2 x)) with _ | e₁
        · rw [h1] at h; simp at h
        · rw [h1,Option.bind_some] at h
          have h1':Lg.find? (fun e => decide (e.1=(schemePM m sh vk prog).seedQ e₀.2 x))=some e₁:=h1
          rw [h1',Option.bind_some]
          erw [Scheme.atS_eq (schemePM m sh vk prog) rfl]
          erw [Scheme.atS_eq (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl] at h
          rw [← Scheme.runLog_runW] at h ⊢
          rw [runW_congr (S:=schemePM m sh vk prog)
            (T:=scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl rfl rfl rfl rfl rfl]
          exact rsim_walk (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) Lg (prog x) sh.levs
            sh.sched _ (kgood_final _ Lg (prog x)) [] [] (prog x) _ _ [] [] body (fun _ => rfl) h
    · simp at h
end Lvm6.V
end
