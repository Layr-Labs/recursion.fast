import MultiproofCodec
import SmallCapsVerify
import SmallCapsRestore
import SmallCapsDense

-- MultiproofCodecSound.lean
section
set_option autoImplicit false
namespace RecursionFast.Multiproof
def logDigest (L:Log) (query:ByteArray):Option Digest :=
  (L.find? fun pair => decide (pair.1=query)).map Prod.snd
def walkLog (L:Log) (position:Nat):List Digest→Nat→Digest→Option Digest
  | [],_,digest => some digest
  | sibling::rest,h,digest =>
    (logDigest L (branchInput (position.testBit h) digest sibling)).bind
      (walkLog L position rest (h+1))
theorem walkLog_append (L:Log) (p:Nat) (ss ts:List Digest) (h:Nat) (a:Digest) :
    walkLog L p (ss++ts) h a =
      (walkLog L p ss h a).bind (walkLog L p ts (h+ss.length)):=by
  induction ss generalizing h a with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append,walkLog,Option.bind_assoc,List.length_cons]
    apply congrArg (Option.bind (logDigest L (branchInput (p.testBit h) a s)))
    funext v
    rw [ih,show h + 1 + ss.length=h + (ss.length + 1) by omega]
def verifyOpeningLog (L:Log) (p:Opening):Option Digest :=
  (logDigest L p.row).bind (walkLog L p.position p.siblings 0)
def Prefix.Good (L:Log) (h:Nat) (p:Prefix):Prop :=
  p.siblingsRev.length=h∧verifyOpeningLog L p.toOpening=some p.current
private theorem runLog_query {α:Type} (L:Log) (q:ByteArray) (f:Digest→α) :
    (OProg.query q (fun a => OProg.ret (f a))).runLog L=(logDigest L q).map f:=by
  unfold OProg.runLog logDigest
  cases L.find? (fun pair => decide (pair.1=q)) <;> rfl
theorem hashLeaf_good (L:Log) (p:Opening) (q:Prefix)
    (ok:(hashLeaf p).runLog L=some q):q.Good L 0:=by
  rw [hashLeaf,runLog_query] at ok
  obtain ⟨answer,h,rfl⟩:=Option.map_eq_some_iff.mp ok
  exact ⟨rfl,by simp [verifyOpeningLog,Prefix.toOpening,h,walkLog]⟩
theorem hashParent_good (L:Log) (h:Nat) (p:Prefix) (s:Digest) (q:Prefix)
    (hp:p.Good L h) (ok:(hashParent h (p,s)).runLog L=some q):q.Good L (h+1):=by
  rw [hashParent,branchInputFast_eq,runLog_query] at ok
  obtain ⟨answer,he,rfl⟩:=Option.map_eq_some_iff.mp ok
  refine ⟨by simp [hp.1],?_⟩
  obtain ⟨n,replay⟩:=hp
  change (logDigest L p.row).bind (walkLog L p.position p.siblingsRev.reverse 0)=some p.current at replay
  change verifyOpeningLog L ⟨p.position,p.row,(s :: p.siblingsRev).reverse⟩=some answer
  rw [List.reverse_cons,verifyOpeningLog]
  dsimp only at he ⊢
  have path:walkLog L p.position (p.siblingsRev.reverse ++ [s]) 0=fun d =>
      (walkLog L p.position p.siblingsRev.reverse 0 d).bind
        (walkLog L p.position [s] (0 + p.siblingsRev.reverse.length)) :=
    funext (walkLog_append L p.position p.siblingsRev.reverse [s] 0)
  rw [path,← Option.bind_assoc,replay,Option.bind_some,List.length_reverse,n,Nat.zero_add,walkLog,he]
  rfl
private theorem mapOption_mem {α β:Type} (f:α→Option β) (xs:List α) (ys:List β)
    (ok:xs.mapM f=some ys) :
    ∀ y∈ys,∃ x∈xs,f x=some y:=by
  induction xs generalizing ys with
  | nil =>
    cases ok
    simp
  | cons x xs ih =>
    cases hf:f x with
    | none => simp [List.mapM_cons,hf] at ok
    | some y =>
      cases hr:xs.mapM f with
      | none => simp [List.mapM_cons,hf,hr] at ok
      | some rest =>
        have eq:y::rest=ys:=by simpa [List.mapM_cons,hf,hr] using ok
        subst ys
        intro a h
        rcases List.mem_cons.mp h with h | h
        · subst a
          exact ⟨x,List.mem_cons_self,hf⟩
        · obtain ⟨z,hz,ha⟩:=ih _ hr a h
          exact ⟨z,List.mem_cons_of_mem _ hz,ha⟩
theorem mapO_mem {α β:Type} (f:α→OProg β) (L:Log) (xs:List α) (ys:List β)
    (ok:(mapO f xs).runLog L=some ys) :
    ∀ y∈ys,∃ x∈xs,(f x).runLog L=some y :=
  mapOption_mem _ _ _ (by simpa only [mapO_runLog] using ok)
theorem climb_good (L:Log) (d h:Nat) (ps:List Prefix) (r:Reader) (out:List Prefix)
    (final:Reader) (hs : ∀ p∈ps,p.Good L h)
    (ok:(climb d h ps r).runLog L=some (some (out,final))) :
    ∀ p∈out,p.Good L (h+d):=by
  induction d generalizing h ps r out final with
  | zero =>
    cases ok
    simpa using hs
  | succ d ih =>
    cases hin:readSiblings h ps r with
    | none => simp [climb,hin,OProg.runLog] at ok
    | some input =>
      obtain ⟨pairs,next⟩:=input
      rw [climb,hin,runLog_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨hashes,hh,ht⟩:=ok
      have allGood : ∀ p∈hashes,p.Good L (h+1):=by
        intro p hp
        obtain ⟨⟨q,s⟩,hmem,hquery⟩:=mapO_mem _ _ _ _ hh p hp
        have member:q∈ps:=by
          have mapped:=List.mem_map_of_mem (f:=Prod.fst) hmem
          rwa [readSiblings_firsts h ps r pairs next hin] at mapped
        exact hashParent_good L h q s p (hs q member) hquery
      have result:=ih _ _ _ _ _ allGood ht
      simpa [Nat.add_assoc,Nat.add_comm 1 d] using result
theorem openCompressed_good (L:Log) (d zeros tailBytes rowBytes:Nat)
    (fillTail:Nat→ByteArray→ByteArray) (ps:List Nat) (r:Reader)
    (out:List Prefix) (final:Reader)
    (ok:(openCompressed d zeros tailBytes rowBytes fillTail ps r).runLog L=some (some (out,final))) :
    ∀ p∈out,p.Good L d:=by
  cases h:readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.runLog] at ok
  | some input =>
    obtain ⟨rows,next⟩:=input
    rw [openCompressed,h,runLog_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨hashed,hh,ht⟩:=ok
    have good : ∀ p∈hashed,p.Good L 0:=by
      intro p hp
      obtain ⟨o,_,hq⟩:=mapO_mem _ _ _ _ hh p hp
      exact hashLeaf_good L o p hq
    simpa using climb_good L d 0 hashed next out final good ht
private theorem mapOption_projection {α β γ:Type} (f:α→Option β) (g:β→γ) (h:α→γ)
    (preserves : ∀ a b,f a=some b→g b=h a) (as:List α) (bs:List β)
    (ok:as.mapM f=some bs):bs.map g=as.map h:=by
  induction as generalizing bs with
  | nil => cases ok; rfl
  | cons a as ih =>
    cases hf:f a with
    | none => simp [List.mapM_cons,hf] at ok
    | some b =>
      cases tail:as.mapM f with
      | none => simp [List.mapM_cons,hf,tail] at ok
      | some ys =>
        have eq:b :: ys=bs:=by simpa [List.mapM_cons,hf,tail] using ok
        subst bs
        rw [List.map_cons,List.map_cons,preserves a b hf,ih _ tail]
theorem climb_positions (L:Log) (d h:Nat) (ps:List Prefix) (r:Reader) (out:List Prefix)
    (final:Reader) (ok:(climb d h ps r).runLog L=some (some (out,final))) :
    out.map Prefix.position=ps.map Prefix.position:=by
  induction d generalizing h ps r out final with
  | zero => cases ok; rfl
  | succ d ih =>
    cases hin:readSiblings h ps r with
    | none => simp [climb,hin,OProg.runLog] at ok
    | some input =>
      obtain ⟨pairs,next⟩:=input
      rw [climb,hin,runLog_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨hashes,hh,ht⟩:=ok
      have projection:hashes.map Prefix.position=pairs.map (fun p => p.1.position):=by
        rw [mapO_runLog] at hh
        apply mapOption_projection _ _ _ _ _ _ hh
        intro p q H
        rw [hashParent,branchInputFast_eq,runLog_query] at H
        obtain ⟨_,_,rfl⟩:=Option.map_eq_some_iff.mp H
        rfl
      rw [ih _ _ _ _ _ ht,projection]
      have mapped:=congrArg (List.map Prefix.position) (readSiblings_firsts h ps r pairs next hin)
      simpa only [List.map_map,Function.comp_def] using mapped
theorem openCompressed_positions (L:Log) (d zeros tailBytes rowBytes:Nat)
    (fillTail:Nat→ByteArray→ByteArray) (ps:List Nat) (r:Reader)
    (out:List Prefix) (final:Reader)
    (ok:(openCompressed d zeros tailBytes rowBytes fillTail ps r).runLog L=some (some (out,final))) :
    out.map Prefix.position=ps:=by
  cases h:readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.runLog] at ok
  | some input =>
    obtain ⟨rows,next⟩:=input
    rw [openCompressed,h,runLog_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨hashes,hh,ht⟩:=ok
    rw [climb_positions L d 0 hashes next out final ht]
    rw [mapO_runLog] at hh
    refine (mapOption_projection _ Prefix.position Opening.position ?_ _ _ hh).trans
      (readRowsAux_positions _ _ _ _ _ _ _ _ _ h)
    intro p q H
    rw [hashLeaf,runLog_query] at H
    obtain ⟨_,_,rfl⟩:=Option.map_eq_some_iff.mp H
    rfl
theorem climb_queries_le (H:ByteArray→Digest) (d h:Nat) (ps:List Prefix) (r:Reader) :
    ((climb d h ps r).queries H).length≤ps.length*d:=by
  induction d generalizing h ps r with
  | zero => simp [climb,OProg.queries]
  | succ d ih =>
    cases hex:readSiblings h ps r with
    | none => simp [climb,hex,OProg.queries]
    | some input =>
      obtain ⟨pairs,next⟩:=input
      have count:pairs.length=ps.length:=by
        simpa using congrArg List.length (readSiblings_firsts h ps r pairs next hex)
      rw [climb,hex,OProg.queries_bind,List.length_append,
          mapO_queries_length _ _ 1 (fun _ => rfl)]
      calc
        pairs.length*1 + ((climb d (h+1) ((mapO (hashParent h) pairs).run H) next).queries H).length
            ≤ pairs.length*1 + ((mapO (hashParent h) pairs).run H).length*d :=
          Nat.add_le_add_left (ih _ _ _) _
        _=ps.length*(d+1):=by
          rw [mapO_run_length,count]
          simp [Nat.mul_succ,Nat.add_comm]
theorem openCompressed_queries_le (H:ByteArray→Digest) (d zeros tailBytes rowBytes:Nat)
    (fillTail:Nat→ByteArray→ByteArray) (ps:List Nat) (r:Reader) :
    ((openCompressed d zeros tailBytes rowBytes fillTail ps r).queries H).length≤ps.length*(d+1):=by
  cases h:readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.queries]
  | some input =>
    obtain ⟨rows,next⟩:=input
    have count:rows.length=ps.length:=by
      simpa using congrArg List.length (readRowsAux_positions zeros tailBytes rowBytes fillTail ps (Array.mkEmpty ps.length) r rows next h)
    rw [openCompressed,h,OProg.queries_bind,List.length_append,
        mapO_queries_length hashLeaf H 1 (fun _ => rfl)]
    calc
      rows.length*1 + ((climb d 0 ((mapO hashLeaf rows).run H) next).queries H).length
          ≤ rows.length*1 + ((mapO hashLeaf rows).run H).length*d :=
        Nat.add_le_add_left (climb_queries_le _ _ _ _ _) _
      _=ps.length*(d+1):=by
        rw [mapO_run_length,count]
        simp [Nat.mul_succ,Nat.add_comm]
def OProgHolds {α:Type} (P:α→Prop):OProg α→Prop
  | .ret a => P a
  | .query _ k => ∀ d,OProgHolds P (k d)
theorem oprog_holds_mono {α:Type} {p:OProg α} {P Q:α→Prop}
    (hp:OProgHolds P p) (h : ∀ a,P a→Q a):OProgHolds Q p:=by
  induction p with
  | ret a => exact h a hp
  | query q f ih => intro d; exact ih d (hp d)
theorem oprog_bind_congr_holds {α β:Type} {p:OProg α} {P:α→Prop}
    (hp:OProgHolds P p) {k1 k2:α→OProg β} (hk : ∀ a,P a→k1 a=k2 a) :
    p.bind k1=p.bind k2:=by
  induction p with
  | ret a => exact hk a hp
  | query q k ih =>
    simp only [OProg.bind]
    congr 1
    funext d
    exact ih d (hp d)
theorem oprog_holds_bind {α β:Type} {p:OProg α} {P:α→Prop} {Q:β→Prop} {k:α→OProg β}
    (hp:OProgHolds P p) (hk : ∀ a,P a→OProgHolds Q (k a)):OProgHolds Q (p.bind k):=by
  induction p with
  | ret a => exact hk a hp
  | query q f ih =>
    intro d
    exact ih d (hp d)
theorem mapO_holds {α β:Type} {f:α→OProg β} {P:α→Prop} {Q:β→Prop}
    (hf : ∀ x,P x→OProgHolds Q (f x)) :
    ∀ xs:List α,(∀ x∈xs,P x)→OProgHolds (fun ys => ys.length=xs.length ∧ ∀ y∈ys,Q y) (mapO f xs)
  | [],_ => ⟨rfl,fun _ h => by cases h⟩
  | x :: xs,hx =>
    oprog_holds_bind (hf x (hx x (by simp))) fun y hy =>
      oprog_holds_bind (mapO_holds hf xs fun z hz => hx z (by simp [hz])) fun zs hzs =>
        ⟨by simp [hzs.1],fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hy
          · exact hzs.2 w hw⟩
theorem climb_holds (d h:Nat) (ps:List Prefix) (r:Reader)
    (hs : ∀ p∈ps,p.siblingsRev.length=h) :
    OProgHolds (fun res => match res with
      | none => True
      | some (out,_) => out.length=ps.length ∧ ∀ p∈out,p.siblingsRev.length=h + d)
      (climb d h ps r):=by
  induction d generalizing h ps r with
  | zero => exact ⟨rfl,fun p hp => by simpa using hs p hp⟩
  | succ d ih =>
    rw [climb]
    cases hin:readSiblings h ps r with
    | none => trivial
    | some entry =>
      obtain ⟨pairs,reader⟩:=entry
      have hlen:pairs.length=ps.length:=by
        simpa using congrArg List.length (readSiblings_firsts h ps r pairs reader hin)
      have hmem : ∀ q∈pairs,q.1.siblingsRev.length=h:=by
        intro q hq
        have mapped:=List.mem_map_of_mem (f:=Prod.fst) hq
        rw [readSiblings_firsts h ps r pairs reader hin] at mapped
        exact hs q.1 mapped
      refine oprog_holds_bind
        (mapO_holds (f:=hashParent h) (P:=fun q:Prefix × Digest => q.1.siblingsRev.length=h)
          (Q:=fun q:Prefix => q.siblingsRev.length=h + 1)
          (fun q hq _ => by simp [OProgHolds,hq]) pairs hmem) fun hashed hhashed => ?_
      refine oprog_holds_mono (ih (h + 1) hashed reader hhashed.2) fun res hres => ?_
      cases res with
      | none => trivial
      | some out =>
        refine ⟨hres.1.trans (hhashed.1.trans hlen),fun p hp => ?_⟩
        have:=hres.2 p hp
        omega
theorem openCompressed_holds (d zeros tailBytes rowBytes:Nat)
    (fillTail:Nat→ByteArray→ByteArray) (ps:List Nat) (r:Reader) :
    OProgHolds (fun res => match res with
      | none => True
      | some (out,_) => out.length=ps.length ∧ ∀ p∈out,p.siblingsRev.length=d)
      (openCompressed d zeros tailBytes rowBytes fillTail ps r):=by
  rw [openCompressed]
  cases h:readRows zeros tailBytes rowBytes fillTail ps r with
  | none => trivial
  | some entry =>
    obtain ⟨rows,next⟩:=entry
    have hlen:rows.length=ps.length:=by
      simpa using congrArg List.length
        (readRowsAux_positions zeros tailBytes rowBytes fillTail ps (Array.mkEmpty ps.length) r rows next h)
    refine oprog_holds_bind
      (mapO_holds (f:=hashLeaf) (P:=fun _:Opening => True)
        (Q:=fun q:Prefix => q.siblingsRev.length=0)
        (fun _ _ _ => rfl) rows (fun _ _ => trivial)) fun heads hheads => ?_
    refine oprog_holds_mono (climb_holds d 0 heads next hheads.2) fun res hres => ?_
    cases res with
    | none => trivial
    | some out =>
      exact ⟨hres.1.trans (hheads.1.trans hlen),fun p hp => by simpa using hres.2 p hp⟩
end RecursionFast.Multiproof
end

-- SmallCapsSlices.lean
section
namespace Multiproof.SmallCaps.Slices
theorem exact_substrings {raw a b:ByteArray} {off:Nat}
    (havail:off + a.size + b.size≤raw.size)
    (he:raw.extract off (off + (a ++ b).size)=a ++ b) :
    raw.extract off (off + a.size)=a ∧
      raw.extract (off + a.size) (off + a.size + b.size)=b:=by
  rw [ByteArray.size_append,← Nat.add_assoc] at he
  have split:=ByteArray.extract_eq_extract_append_extract (a:=raw) (i:=off)
    (k:=off + a.size + b.size) (off + a.size) (by omega) (by omega)
  have parts:=split.symm.trans he
  have leftSize:(raw.extract off (off + a.size)).size=a.size:=by
    rw [ByteArray.size_extract,Nat.min_eq_left (by omega),Nat.add_sub_cancel_left]
  have left:=ByteArray.append_inj_left parts leftSize
  rw [left] at parts
  exact ⟨left,(ByteArray.append_right_inj a).mp parts⟩
def offsets (off width count:Nat):List Nat :=
  (List.range count).map fun i => off + i * width
theorem offsets_cons (off width count:Nat) :
    offsets off width (count + 1)=off :: offsets (off + width) width count:=by
  rw [offsets,offsets,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def,Nat.zero_mul,Nat.add_zero,List.cons.injEq]
  refine ⟨trivial,List.map_congr_left ?_⟩
  intro i _
  rw [Nat.succ_mul]
  omega
end Multiproof.SmallCaps.Slices
end

-- SmallCapsOpenLog.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof
def pathBytes:List Digest→ByteArray
  | [] => ByteArray.empty
  | d :: ds => digestBytes d ++ pathBytes ds
@[simp] theorem pathBytes_size (ds:List Digest):(pathBytes ds).size=32 * ds.length:=by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [pathBytes,ByteArray.size_append,ih]
    have sz:(digestBytes d).size=32:=by simp [digestBytes,ByteArray.size]
    rw [sz,List.length_cons]
    omega
theorem pathBytes_fold (ds:List Digest) (start:ByteArray) :
    ds.foldl (fun b d => b ++ digestBytes d) start=start ++ pathBytes ds:=by
  induction ds generalizing start with
  | nil => simp [pathBytes]
  | cons d ds ih =>
    simp only [List.foldl_cons,pathBytes,ih,ByteArray.append_assoc]
def record (p:Prefix):ByteArray:=p.row ++ pathBytes p.siblingsRev.reverse
def records:List Prefix→ByteArray
  | [] => ByteArray.empty
  | p :: ps => record p ++ records ps
theorem encodeOpenings_eq (ps:List Prefix):encodeOpenings ps=records ps:=by
  have fold (acc:ByteArray):ps.foldl
      (fun acc p => p.toOpening.siblings.foldl (fun b d => b ++ digestBytes d) (acc ++ p.toOpening.row)) acc =
      acc ++ records ps:=by
    induction ps generalizing acc with
    | nil => simp [records]
    | cons p ps ih =>
      rw [List.foldl_cons,ih,pathBytes_fold]
      simp only [Prefix.toOpening,records,record,ByteArray.append_assoc]
  simpa [encodeOpenings] using fold ByteArray.empty
theorem log_query {α:Type} (log:Log) (q:ByteArray) (thenDo:Digest→OProg α) :
    (OProg.query q thenDo).runLog log=(logDigest log q).bind fun d => (thenDo d).runLog log:=by
  rw [OProg.runLog,logDigest]
  cases log.find? (fun e => decide (e.1=q)) <;> rfl
theorem climb_replayLog (log:Log) (raw:Proof) (p h off:Nat) (ss:List Digest)
    (start top:Digest) (k:Digest→Nat→OProg Bool)
    (fits:off + (pathBytes ss).size≤raw.size)
    (bytes:raw.extract off (off + (pathBytes ss).size)=pathBytes ss)
    (valid:walkLog log p ss h start=some top)
    (hk:(k top (off + (pathBytes ss).size)).runLog log=some true) :
    (climbN raw ss.length start (p / 2 ^ h) off k).runLog log=some true:=by
  induction ss generalizing h off start with
  | nil =>
    change some start=some top at valid
    cases valid
    simpa only [List.length_nil,climbN,pathBytes,ByteArray.size_empty,Nat.add_zero] using hk
  | cons sib ss ih =>
    have dsize:(digestBytes sib).size=32:=by simp [digestBytes,ByteArray.size]
    have spl:off + 32 + (pathBytes ss).size≤raw.size:=by
      simpa only [pathBytes,ByteArray.size_append,dsize,Nat.add_assoc] using fits
    obtain ⟨left,right⟩:=Slices.exact_substrings
      (raw:=raw) (a:=digestBytes sib) (b:=pathBytes ss) (off:=off)
      (by simpa only [dsize] using spl) (by simpa only [pathBytes] using bytes)
    simp only [dsize] at left right
    change (logDigest log (branchInput (p.testBit h) start sib)).bind _=_ at valid
    obtain ⟨mid,hm,hvalid⟩:=Option.bind_eq_some_iff.mp valid
    have query :
        (if (p / 2 ^ h) % 2=0 then digestBytes (Multiproof.TruncatedMerkle.trimDigest start) ++ raw.extract off (off + 32)
          else raw.extract off (off + 32) ++ digestBytes (Multiproof.TruncatedMerkle.trimDigest start))=branchInput (p.testBit h) start sib:=by
      rw [left,branchInput,Nat.testBit_eq_decide_div_mod_eq]
      have append_eq (a b:Digest) :
          digestBytes a ++ digestBytes b=Lvm.FS.toQ (a.toList ++ b.toList):=by
        apply ByteArray.ext
        simp [digestBytes,Lvm.FS.toQ,ByteArray.data_append,Vector.toList]
      by_cases zero:(p / 2 ^ h) % 2=0
      · simp [zero,Lvm.FS.pathQuery,append_eq]
      · have one:(p / 2 ^ h) % 2=1:=by omega
        simp [one,Lvm.FS.pathQuery,append_eq]
    rw [List.length_cons,climbN,if_neg (by omega : ¬ raw.size < off + 32),log_query,query,hm]
    simp only [Option.bind]
    have division:p / 2 ^ h / 2=p / 2 ^ (h + 1):=by
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
    rw [division]
    exact ih _ _ mid spl right hvalid (by
      simpa only [pathBytes,ByteArray.size_append,dsize,Nat.add_assoc] using hk)
def ValidOpening (log:Log) (raw:Proof) (co ht lv lb:Nat) (p:Prefix):Prop :=
  p.row.size=lb∧p.position < 2 ^ ht∧p.Good log (ht - lv) ∧
    Lvm6.V.capHit raw co ht lv p.position p.current=true
theorem record_length {log:Log} {raw:Proof} {co ht lv lb:Nat} {p:Prefix}
    (valid:ValidOpening log raw co ht lv lb p) :
    (record p).size=lb + 32 * (ht - lv):=by
  rw [record,ByteArray.size_append,pathBytes_size,valid.1,List.length_reverse,valid.2.2.1.1]
theorem records_length (log:Log) (raw:Proof) (co ht lv lb:Nat) (opened:List Prefix)
    (valid : ∀ p∈opened,ValidOpening log raw co ht lv lb p) :
    (records opened).size=opened.length * (lb + 32 * (ht - lv)):=by
  induction opened with
  | nil => simp [records]
  | cons p tail ih =>
    rw [records,ByteArray.size_append,record_length (valid p (by simp)),
      ih (fun r hr => valid r (by simp [hr])),List.length_cons,Nat.add_mul,Nat.one_mul]
    exact Nat.add_comm _ _
theorem open_replayLog (log:Log) (raw:Proof) (co ht lv lb:Nat)
    (opened:List Prefix) (off:Nat) (k:Nat→List Nat→OProg Bool)
    (valid : ∀ p∈opened,ValidOpening log raw co ht lv lb p)
    (fits:off + (records opened).size≤raw.size)
    (bytes:raw.extract off (off + (records opened).size)=records opened)
    (hk:(k (off + (records opened).size)
      (Slices.offsets off (lb + 32 * (ht - lv)) opened.length)).runLog log=some true) :
    (openN raw co ht lv lb (opened.map Prefix.position) off k).runLog log=some true:=by
  induction opened generalizing off k with
  | nil =>
    simpa only [List.map_nil,List.length_nil,records,ByteArray.size_empty,Nat.add_zero,
      Slices.offsets,List.range_zero,openN] using hk
  | cons p tail ih =>
    have hv:=valid p (by simp)
    have ht' : ∀ q∈tail,ValidOpening log raw co ht lv lb q:=fun q hq => valid q (by simp [hq])
    have hp:=record_length hv
    have fitsSplit:off + (record p).size + (records tail).size≤raw.size:=by
      simpa only [records,ByteArray.size_append,Nat.add_assoc] using fits
    obtain ⟨one,rest⟩:=Slices.exact_substrings
      (raw:=raw) (a:=record p) (b:=records tail) (off:=off) fitsSplit
      (by simpa only [records] using bytes)
    have pathFits:off + p.row.size + (pathBytes p.siblingsRev.reverse).size≤raw.size:=by
      simp only [record,ByteArray.size_append] at fitsSplit
      omega
    obtain ⟨row,paths⟩:=Slices.exact_substrings pathFits (by simpa only [record] using one)
    rw [hv.1] at row paths
    have split:off + lb + (pathBytes p.siblingsRev.reverse).size=off + (record p).size:=by
      rw [record,ByteArray.size_append,hv.1,Nat.add_assoc]
    have good:=hv.2.2.1.2
    change (logDigest log p.row).bind (walkLog log p.position p.siblingsRev.reverse 0)=_ at good
    obtain ⟨start,hstart,hwalk⟩:=Option.bind_eq_some_iff.mp good
    rw [List.map_cons,openN,if_neg (by omega),log_query,row,hstart]
    simp only [Option.bind]
    rw [Nat.mod_eq_of_lt hv.2.1]
    have run:=climb_replayLog log raw p.position 0 (off+lb) p.siblingsRev.reverse start p.current
      (fun top next => if Lvm6.V.capHit raw co ht lv p.position top then
        openN raw co ht lv lb (tail.map Prefix.position) next (fun last os => k last (off :: os))
        else .ret false)
      (by simpa only [hv.1] using pathFits) paths hwalk ?_
    · simpa [hv.2.2.1.1] using run
    · rw [split,if_pos hv.2.2.2]
      apply ih _ _ ht' fitsSplit rest
      rw [List.length_cons,Slices.offsets_cons,records,ByteArray.size_append,hp,← Nat.add_assoc] at hk
      simpa only [hp] using hk
end Multiproof.SmallCaps
end

-- SmallCapsTransportLog.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof
namespace Schedule
variable {A B:Type} (P:Prims A) (Q:Prims B) (levs:List Lev)
variable (R:A→B→Prop)
variable (skip:R P.skip Q.skip)
variable (seq : ∀ a b x y,R a x→R b y→R (P.seq a b) (Q.seq x y))
variable (rd : ∀ w,R (P.rd w) (Q.rd w))
variable (draw : ∀ chk upd,R (P.draw chk upd) (Q.draw chk upd))
variable (cap : ∀ ht wd,R (P.cap ht wd) (Q.cap ht wd))
variable (reset:R P.reset Q.reset)
variable (opn : ∀ i,R (P.opn i) (Q.opn i))
include skip seq in
theorem repeats (a:A) (b:B) (h:R a b) (n:Nat) :
    R (P.rep a n) (Q.rep b n):=by
  induction n with
  | zero => exact skip
  | succ n ih => exact seq _ _ _ _ h ih
include skip seq draw in
theorem positions (ht:Nat) (cs:List Nat) :
    R (P.posRest ht cs) (Q.posRest ht cs):=by
  induction cs with
  | nil => exact skip
  | cons c cs ih => exact seq _ _ _ _ (draw _ _) ih
include skip seq rd draw cap reset opn in
theorem item (a:Lvm6.V.Item):R (P.item levs a) (Q.item levs a):=by
  cases a with
  | E n => exact repeats P Q R skip seq _ _ (rd 16) n
  | K n => exact repeats P Q R skip seq _ _ (rd 8) n
  | cap i => exact cap _ _
  | G g => exact seq _ _ _ _ (rd 8) (draw _ _)
  | D n => exact repeats P Q R skip seq _ _ (draw _ _) n
  | B => exact draw _ _
  | pos i g =>
    exact seq _ _ _ _ reset (seq _ _ _ _ (rd 8)
      (seq _ _ _ _ (draw _ _) (positions P Q R skip seq draw _ _)))
  | «open» i => exact opn i
include skip seq rd draw cap reset opn in
theorem walk (actions:List Lvm6.V.Item):R (P.walk levs actions) (Q.walk levs actions):=by
  induction actions with
  | nil => exact skip
  | cons a actions ih => exact seq _ _ _ _ (item P Q levs R skip seq rd draw cap reset opn a) ih
end Schedule
def Forwards (p:Step):Prop :=
  ∀ s k log out,(p s k).runLog log=some (some out) →
    ∃ s',(k s').runLog log=some (some out)
theorem walk_forwards (front:Proof) (levs:List Lev) (actions:List Lvm6.V.Item) :
    Forwards ((primitives front levs).walk levs actions):=by
  let P:=primitives front levs
  refine Schedule.walk P P levs (fun a _ => Forwards a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro s k log out h
    exact ⟨s,h⟩
  · intro a b _ _ ha hb s k log out h
    obtain ⟨s',tail⟩:=ha _ _ _ _ h
    exact hb _ _ _ _ tail
  · intro w s k log out h
    simp only [P,primitives] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_,h⟩
  · intro chk upd s k log out h
    simp only [P,primitives] at h
    split at h
    · rw [log_query] at h
      cases e:logDigest log (digestBytes s.cursor.st ++ s.cursor.buf) with
      | none => simp [e] at h
      | some d =>
        simp only [e,Option.bind] at h
        split at h
        · exact ⟨_,h⟩
        · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h
  · intro ht wd s k log out h
    simp only [P,primitives] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_,h⟩
  · intro s k log out h
    exact ⟨_,h⟩
  · intro i s k log out h
    simp only [P,primitives] at h
    split at h
    · rename_i co ht wd f _ _
      split at h
      · simp [OProg.runLog] at h
      · rw [RecursionFast.Multiproof.runLog_bind] at h
        cases e:(openCompressed (ht-capOfL levs ht wd) 0
            (rowTailOf front s.cursor.acc i).bytes (8*min (occL levs ht wd) wd)
            (rowTailOf front s.cursor.acc i).fill s.cursor.ps s.read).runLog log with
        | none => simp [e] at h
        | some result =>
          cases result with
          | none => simp [e,Option.bind,OProg.runLog] at h
          | some batch =>
            obtain ⟨opened,next⟩:=batch
            simp only [e,Option.bind] at h
            split at h
            · split at h
              · simp [OProg.runLog] at h
              · exact ⟨_,h⟩
            · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h
def Supports (raw:Proof) (opened:List ByteArray)
    (compactK:Driver→OProg (Option Decoded)) (rawK:NS→OProg Bool):Prop :=
  ∀ s log,(compactK s).runLog log=some (some (raw,opened)) →
    s.openings.toList <+: opened∧(rawK s.cursor).runLog log=some true
def Refines (raw:Proof) (opened:List ByteArray) (p:Step) (q:NStep):Prop :=
  ∀ k k',Supports raw opened k k' →
    Supports raw opened (fun s => p s k) (fun s => q s k')
theorem skip_refines (front raw:Proof) (opened:List ByteArray) (levs:List Lev) :
    Refines raw opened (primitives front levs).skip (PN raw levs).skip:=by
  intro k k' hk
  exact hk
theorem seq_refines (front raw:Proof) (opened:List ByteArray) (levs:List Lev)
    (p q:Step) (p' q':NStep)
    (hp:Refines raw opened p p') (hq:Refines raw opened q q') :
    Refines raw opened ((primitives front levs).seq p q) ((PN raw levs).seq p' q'):=by
  intro k k' hk
  exact hp _ _ (hq _ _ hk)
theorem read_refines {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (levs:List Lev) (w:Nat) :
    Refines raw opened ((primitives front levs).rd w) ((PN raw levs).rd w):=by
  intro k k' hk s log h
  simp only [primitives] at h
  cases bytes:readField front s.cursor.off w with
  | none => simp [bytes,OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl,fit⟩:=field_restored restored bytes
    simp only [PN,if_neg (show ¬raw.size - s.cursor.off < w by omega)]
    exact hk _ log h
theorem cap_refines {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (levs:List Lev) (ht w:Nat) :
    Refines raw opened ((primitives front levs).cap ht w) ((PN raw levs).cap ht w):=by
  intro k k' hk s log h
  simp only [primitives] at h
  cases bytes:readField front s.cursor.off (32 * 2 ^ capOfL levs ht w) with
  | none => simp [bytes,OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl,fit⟩:=field_restored restored bytes
    simp only [PN,if_neg (show ¬raw.size < s.cursor.off + 32 * 2 ^ capOfL levs ht w by omega)]
    exact hk _ log h
theorem reset_refines (front raw:Proof) (opened:List ByteArray) (levs:List Lev) :
    Refines raw opened (primitives front levs).reset (PN raw levs).reset:=by
  intro k k' hk s log h
  exact hk _ log h
theorem draw_refines (front raw:Proof) (opened:List ByteArray) (levs:List Lev)
    (chk:Nat→Bool) (upd:List Nat→Nat→List Nat) :
    Refines raw opened ((primitives front levs).draw chk upd) ((PN raw levs).draw chk upd):=by
  intro k k' hk s log h
  simp only [primitives] at h
  by_cases fit:32 + s.cursor.buf.size≤queryCap
  · rw [if_pos fit,log_query] at h
    simp only [PN,if_pos fit,log_query]
    cases hd:logDigest log (digestBytes s.cursor.st ++ s.cursor.buf) with
    | none => simp [hd] at h
    | some d =>
      simp only [hd,Option.bind] at h ⊢
      by_cases good:chk (answerBits d)=true
      · simp only [if_pos good] at h ⊢
        exact hk _ log h
      · simp [if_neg good,OProg.runLog] at h
  · simp [if_neg fit,OProg.runLog] at h
private theorem byte_get_in_bounds (b:ByteArray) (i:Nat) (hi:i < b.size) :
    b.get! i=b[i]:=by
  rcases b with ⟨data⟩
  exact getElem!_pos data i hi
theorem capHit_of_packed {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (co ht lv p:Nat) (top:Digest)
    (hc:capHit front co ht lv p top=true) :
    Lvm6.V.capHit raw co ht lv p top=true:=by
  unfold capHit at hc
  dsimp only at hc
  split at hc
  · rename_i hIdx
    split at hc
    · contradiction
    · rename_i bytes hf
      obtain ⟨eq,fits⟩:=field_restored restored hf
      have hBytes:bytes=digestBytes top:=of_decide_eq_true hc
      rw [eq] at hBytes
      unfold Lvm6.V.capHit
      simp only [hIdx,decide_true,Bool.true_and,decide_eq_true_eq]
      apply Vector.ext
      intro j hj
      let start :=  co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))
      simp only [digestAt,Vector.getElem_ofFn]
      change raw.get! (start + j)=top[j]
      have hb:start + j < raw.size:=by dsimp only [start]; omega
      have hSlice:j < (raw.extract start (start + 32)).size:=by
        rw [ByteArray.size_extract,Nat.min_eq_left fits,Nat.add_sub_cancel_left]
        exact hj
      have hTop:j < (digestBytes top).size:=by simpa [digestBytes,ByteArray.size] using hj
      have he:=congrArg (fun b:ByteArray => b[j]!) hBytes
      change (raw.extract start (start + 32))[j]! = (digestBytes top)[j]! at he
      rw [getElem!_pos (raw.extract start (start + 32)) j hSlice,ByteArray.getElem_extract,getElem!_pos (digestBytes top) j hTop] at he
      rw [byte_get_in_bounds _ _ hb]
      exact he
  · contradiction
theorem prefix_push {α:Type} (items:Array α) (x:α) (frames:List α)
    (hp:(items.push x).toList <+: frames) :
    items.toList <+: frames∧frames[items.size]? = some x:=by
  refine ⟨?_,?_⟩
  · apply List.IsPrefix.trans _ hp
    exact ⟨[x],by simp⟩
  · have hget:=List.prefix_iff_getElem?.mp hp
    have he:=hget items.size (by simp)
    rw [Array.getElem_toList,Array.getElem_push_eq] at he
    exact he
theorem open_refines {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (levs:List Lev) (i:Nat) :
    Refines raw opened ((primitives front levs).opn i) ((PN raw levs).opn i):=by
  intro k k' hk s log run
  simp only [primitives] at run
  split at run
  · rename_i co ht wd frame hc hf
    split at run
    · simp [OProg.runLog] at run
    · rename_i fits
      rw [RecursionFast.Multiproof.runLog_bind] at run
      let lv:=capOfL levs ht wd
      let oc:=occL levs ht wd
      let lb:=8 * min oc wd
      let tail:=rowTailOf front s.cursor.acc i
      cases hp:(openCompressed (ht-lv) 0
          tail.bytes lb tail.fill s.cursor.ps s.read).runLog log with
      | none => simp [lv,oc,lb,tail] at hp; simp [hp] at run
      | some result =>
        cases result with
        | none =>
          simp [lv,oc,lb,tail] at hp
          simp [hp,Option.bind,OProg.runLog] at run
        | some batch =>
          obtain ⟨paths,next⟩:=batch
          have hRun:(openCompressed (ht - capOfL levs ht wd) 0
              (rowTailOf front s.cursor.acc i).bytes (8 * min (occL levs ht wd) wd)
              (rowTailOf front s.cursor.acc i).fill s.cursor.ps s.read).runLog log =
              some (some (paths,next)):=hp
          simp only [hRun,Option.bind] at run
          split at run
          · rename_i capPass
            split at run
            · simp [OProg.runLog] at run
            · obtain ⟨pref,cont⟩:=hk _ log run
              obtain ⟨pre,elem⟩:=prefix_push s.openings (encodeOpenings paths) opened pref
              have start:s.cursor.off=frame.start:=by tauto
              have idx:s.openings.size=i:=by tauto
              rw [idx] at elem
              obtain ⟨data,bounds⟩:=payload_restored restored i hf elem
              have pos:=openCompressed_positions _ _ _ _ _ _ _ _ _ _ hp
              have valid : ∀ p∈paths,ValidOpening log raw co ht lv lb p:=by
                intro p hm
                have h:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp capPass p hm)
                exact ⟨(of_decide_eq_true h.1).1,(of_decide_eq_true h.1).2,openCompressed_good _ _ _ _ _ _ _ _ _ _ hp p hm,
                  capHit_of_packed restored _ _ _ _ _ h.2⟩
              refine ⟨pre,?_⟩
              simp only [PN,hc]
              rw [← pos]
              apply open_replayLog _ _ _ _ _ _ paths
              · exact valid
              · rw [← encodeOpenings_eq,start]; exact bounds
              · rw [← encodeOpenings_eq,start]; exact data
              · rw [← encodeOpenings_eq]
                simpa only [← pos,List.length_map,Slices.offsets] using cont
          · simp [OProg.runLog] at run
  · simp [OProg.runLog] at run
theorem walk_refines {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (levs:List Lev) (actions:List Lvm6.V.Item) :
    Refines raw opened ((primitives front levs).walk levs actions) ((PN raw levs).walk levs actions) :=
  Schedule.walk _ _ levs _ (skip_refines front raw opened levs) (seq_refines front raw opened levs)
    (read_refines restored levs) (draw_refines front raw opened levs) (cap_refines restored levs)
    (reset_refines front raw opened levs) (open_refines restored levs) actions
theorem finish_good {front raw:Proof} {opened:List ByteArray} {s:Driver}
    {log:Log} {F:ByteArray→List NV→Bool}
    (h:(finish front F s).runLog log=some (some (raw,opened))) :
    opened=s.openings.toList∧s.openings.toList.map ByteArray.size=[51504,31680,20416] ∧
      raw=weave front s.openings∧s.cursor.off=rawBytes∧F raw s.cursor.acc=true:=by
  unfold finish at h
  split at h
  · simp [OProg.runLog] at h
  · rename_i good
    simp only [OProg.runLog] at h
    split at h
    · rename_i accepted
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h
      exact ⟨rfl,by tauto,rfl,by tauto,accepted⟩
    · simp at h
theorem finish_supports {front raw:Proof} {opened:List ByteArray}
    (restored:Restored front raw opened) (F:ByteArray→List NV→Bool) :
    Supports raw opened (finish front F)
      (fun ns => .ret (F raw ns.acc && decide (raw.size≤ns.off))):=by
  intro s log h
  obtain ⟨rfl,_,_,off,good⟩:=finish_good h
  refine ⟨⟨[],by simp⟩,?_⟩
  simp [OProg.runLog,restored_size restored,off,good]
theorem verifyWith_restored {shape:VShape} {F:ByteArray→List NV→Bool}
    {vk c:Digest} {front payload raw:Proof} {log:Log} {opened:List ByteArray}
    (ok:(verifyWith shape F vk c front payload).runLog log=some (some (raw,opened))) :
    Restored front raw opened:=by
  unfold verifyWith at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rw [log_query,Option.bind_eq_some_iff] at ok
      obtain ⟨a,ha,ok⟩:=ok
      rw [log_query,Option.bind_eq_some_iff] at ok
      obtain ⟨st,hs,ok⟩:=ok
      let initial:Driver:=⟨⟨hdrLen shape,ByteArray.empty,st,[],[],[],0⟩,⟨payload,0,none⟩,#[]⟩
      obtain ⟨last,done⟩:=walk_forwards front shape.levs shape.sched initial _ log _ ok
      obtain ⟨eqOpen,sizes,eqRaw,_,_⟩:=finish_good done
      refine ⟨size,eqOpen ▸ sizes,?_⟩
      simpa [eqOpen] using eqRaw
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok
theorem verifyWith_replays (shape:VShape) (F:ByteArray→List NV→Bool)
    (hk:hdrLen shape≤61944) (vk c:Digest) (front payload:Proof)
    (log:Log) (raw:Proof) (opened:List ByteArray)
    (ok:(verifyWith shape F vk c front payload).runLog log=some (some (raw,opened))) :
    (VS6 shape F vk c raw).runLog log=some true:=by
  unfold verifyWith at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rename_i good
      rw [log_query,Option.bind_eq_some_iff] at ok
      obtain ⟨a,ha,ok⟩:=ok
      rw [log_query,Option.bind_eq_some_iff] at ok
      obtain ⟨st,hs,ok⟩:=ok
      let initial:Driver:=⟨⟨hdrLen shape,ByteArray.empty,st,[],[],[],0⟩,⟨payload,0,none⟩,#[]⟩
      obtain ⟨last,done⟩:=walk_forwards front shape.levs shape.sched initial _ log _ ok
      obtain ⟨eqOpen,sizes,eqRaw,_,_⟩:=finish_good done
      have restored:Restored front raw opened:=by
        refine ⟨size,eqOpen ▸ sizes,?_⟩
        simpa [eqOpen] using eqRaw
      have hdr:=field_restored_at restored (i:=0) (start:=0) (stop:=61944)
        (dest:=0) (off:=0) (len:=hdrLen shape) (by simp [fieldSites]) (by decide) (by simpa using hk)
      simp only [Nat.zero_add,Nat.sub_zero] at hdr
      have fit:hdrLen shape≤raw.size:=by
        rw [restored_size restored]
        unfold rawBytes
        omega
      have goodRaw:hdrOkWith leafStmtF nodeStmtF shape.nStar vk c (raw.extract 0 (hdrLen shape)) &&
          decide (32 + hdrLen shape≤queryCap):=by simpa only [hdr] using good
      have replay:=walk_refines restored shape.levs shape.sched _ _ (finish_supports restored F) initial log ok
      unfold VS6 driveN
      rw [if_pos fit,if_pos goodRaw,log_query,ha]
      simp only [Option.bind]
      rw [hdr,log_query,hs]
      exact replay.2
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok
theorem verifyCompact_replays (shape:VShape) (F:ByteArray→List NV→Bool)
    (h:hdrLen shape≤61944) (vk c:Digest) (packed:Proof) (log:Log)
    (raw:Proof) (openings:List ByteArray)
    (ok:(verifyCompact shape F vk c packed).runLog log=some (some (raw,openings))) :
    (VS6 shape F vk c raw).runLog log=some true:=by
  cases hh:expandFront packed with
  | none => simp [verifyCompact,hh,OProg.runLog] at ok
  | some front =>
    have read:(verifyWith shape F vk c front (packed.extract shortFrontBytes packed.size)).runLog log =
        some (some (raw,openings)):=by simpa only [verifyCompact,hh] using ok
    exact verifyWith_replays shape F h vk c front _ log raw openings read
def SameBytes (hdr:Nat) (π₁ π₂:ByteArray) (acc₁ acc₂:List NV):Prop :=
  π₁.extract 0 hdr=π₂.extract 0 hdr ∧
  List.Forall₂ (fun e₁ e₂ => match e₁,e₂ with
    | .rd o₁ w₁,.rd o₂ w₂ => w₁=w₂∧π₁.extract o₁ (o₁ + w₁)=π₂.extract o₂ (o₂ + w₂)
    | .draw a₁,.draw a₂ => a₁=a₂
    | .cap ht₁ w₁,.cap ht₂ w₂ => ht₁=ht₂∧w₁=w₂
    | .rows i₁ ps₁ wd₁ oc₁ lb₁ os₁,.rows i₂ ps₂ wd₂ oc₂ lb₂ os₂ =>
      i₁=i₂∧ps₁=ps₂∧wd₁=wd₂∧oc₁=oc₂∧lb₁=lb₂ ∧
      List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb₁)=π₂.extract o₂ (o₂ + lb₂)) os₁ os₂
    | _,_ => False) acc₁ acc₂
def ValExt (hdr:Nat) (F:ByteArray→List NV→Bool):Prop :=
  ∀ π₁ π₂ acc₁ acc₂,SameBytes hdr π₁ π₂ acc₁ acc₂→F π₁ acc₁=F π₂ acc₂
private theorem extract_append_prefix (a b:ByteArray) {i j:Nat} (hij:i≤j) (h:j≤a.size) :
    (a ++ b).extract i j=a.extract i j:=by
  rw [ByteArray.extract_append,Nat.sub_eq_zero_of_le (by omega:i≤a.size),
    Nat.sub_eq_zero_of_le h]
  simp
private theorem extract_of_prefix {front view:ByteArray}
    (hv:view.extract 0 front.size=front) {pos len:Nat} (h:pos + len≤front.size) :
    view.extract pos (pos + len)=front.extract pos (pos + len):=by
  rw [← hv,ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,Nat.min_eq_left h]
private theorem records_length_pure (lb path:Nat) : ∀ (opened:List Prefix),
    (∀ p∈opened,p.row.size=lb∧p.siblingsRev.length=path) →
    (records opened).size=opened.length * (lb + 32 * path)
  | [],_ => by simp [records]
  | p :: ps,h => by
    have hp:=h p (by simp)
    have hr:(record p).size=lb + 32 * path:=by
      rw [record,ByteArray.size_append,pathBytes_size,hp.1,List.length_reverse,hp.2]
    rw [records,ByteArray.size_append,hr,records_length_pure lb path ps (fun q hq => h q (by simp [hq])),
      List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
private theorem records_extract_row (lb path:Nat) : ∀ (opened:List Prefix),
    (∀ p∈opened,p.row.size=lb∧p.siblingsRev.length=path) →
    ∀ k (hk:k < opened.length),
      (records opened).extract (k * (lb + 32 * path)) (k * (lb + 32 * path) + lb)=opened[k].row
  | [],_,k,hk => by cases hk
  | p :: ps,h,0,_ => by
    have hp:=h p (by simp)
    simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero,records,record,ByteArray.append_assoc]
    rw [extract_append_prefix p.row _ (Nat.zero_le _) (by omega),← hp.1,ByteArray.extract_zero_size]
  | p :: ps,h,k + 1,hk => by
    have hp:=h p (by simp)
    have hr:(record p).size=lb + 32 * path:=by
      rw [record,ByteArray.size_append,pathBytes_size,hp.1,List.length_reverse,hp.2]
    have hk':k < ps.length:=by simpa using hk
    have hstep:(k + 1) * (lb + 32 * path)=(record p).size + k * (lb + 32 * path):=by
      rw [hr,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [records,hstep,Nat.add_assoc,ByteArray.extract_append_size_add]
    exact records_extract_row lb path ps (fun q hq => h q (by simp [hq])) k hk'
private theorem concatRows_size (lb:Nat) : ∀ (opened:List Prefix),
    (∀ p∈opened,p.row.size=lb)→(concatRows opened).size=opened.length * lb
  | [],_ => by simp [concatRows]
  | p :: ps,h => by
    rw [concatRows,ByteArray.size_append,h p (by simp),
      concatRows_size lb ps (fun q hq => h q (by simp [hq])),List.length_cons,Nat.add_mul,Nat.one_mul,
      Nat.add_comm]
private theorem concatRows_extract_row (lb:Nat) : ∀ (opened:List Prefix),
    (∀ p∈opened,p.row.size=lb) →
    ∀ k (hk:k < opened.length),
      (concatRows opened).extract (k * lb) (k * lb + lb)=opened[k].row
  | [],_,k,hk => by cases hk
  | p :: ps,h,0,_ => by
    have hp:=h p (by simp)
    simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero,concatRows]
    rw [extract_append_prefix p.row _ (Nat.zero_le _) (by omega),← hp,ByteArray.extract_zero_size]
  | p :: ps,h,k + 1,hk => by
    have hp:=h p (by simp)
    have hk':k < ps.length:=by simpa using hk
    have hstep:(k + 1) * lb=p.row.size + k * lb:=by rw [hp,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [concatRows,hstep,Nat.add_assoc,ByteArray.extract_append_size_add]
    exact concatRows_extract_row lb ps (fun q hq => h q (by simp [hq])) k hk'
private theorem forall₂_imp {α β:Type} {R S:α→β→Prop} (hRS : ∀ a b,R a b→S a b) :
    ∀ {l₁:List α} {l₂:List β},List.Forall₂ R l₁ l₂→List.Forall₂ S l₁ l₂
  | [],[],List.Forall₂.nil => List.Forall₂.nil
  | _ :: _,_ :: _,List.Forall₂.cons h hr => List.Forall₂.cons (hRS _ _ h) (forall₂_imp hRS hr)
private theorem forall₂_append {α β:Type} {R:α→β→Prop} :
    ∀ {l₁ m₁:List α} {l₂ m₂:List β},
      List.Forall₂ R l₁ l₂→List.Forall₂ R m₁ m₂→List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | [],_,[],_,List.Forall₂.nil,hm => hm
  | _ :: _,_,_ :: _,_,List.Forall₂.cons h hr,hm => List.Forall₂.cons h (forall₂_append hr hm)
private theorem forall₂_map_range {α β:Type} {R:α→β→Prop} {f:Nat→α} {g:Nat→β} :
    ∀ n,(∀ k,k < n→R (f k) (g k))→List.Forall₂ R ((List.range n).map f) ((List.range n).map g)
  | 0,_ => List.Forall₂.nil
  | n + 1,h => by
    rw [List.range_succ,List.map_append,List.map_append,List.map_singleton,List.map_singleton]
    exact forall₂_append (forall₂_map_range n fun k hk => h k (by omega))
      (List.Forall₂.cons (h n (by omega)) List.Forall₂.nil)
private theorem readFieldPos_bounds {frontSize off size pos:Nat}
    (h:readFieldPos frontSize off size=some pos):pos + size≤frontSize:=by
  unfold readFieldPos at h
  dsimp only at h
  cases hf:List.find? (fun (start,stop,_) => start≤off && off+size≤stop)
      [(0,61944,0),(113448,114088,61944),(145768,154320,62584),(174736,rawBytes,71136)] with
  | none => rw [hf] at h; cases h
  | some r =>
    rw [hf] at h
    dsimp only at h
    split at h
    · rename_i hle
      cases h
      exact hle
    · cases h
private def EntryMatch (front:ByteArray) (openings:Array ByteArray) (view:ByteArray):NV→NV→Prop
  | .rd o w,.rd pos w' =>
    w=w'∧readField front o w=some (front.extract pos (pos + w)) ∧
    pos + w≤front.size∧view.extract pos (pos + w)=front.extract pos (pos + w)
  | .draw a,.draw a' => a=a'
  | .cap ht w,.cap ht' w' => ht=ht'∧w=w'
  | .rows i ps wd oc lb os,.rows i' ps' wd' oc' lb' os' =>
    i=i'∧ps=ps'∧wd=wd'∧oc=oc'∧lb=lb' ∧
    ∃ (f:Frame) (out:ByteArray),
      frames[i]? = some f∧openings[i]? = some out ∧
      List.Forall₂ (fun o o' =>
        f.start≤o∧o - f.start + lb≤out.size ∧
        o' + lb≤view.size ∧
        view.extract o' (o' + lb)=out.extract (o - f.start) (o - f.start + lb)) os os'
  | _,_ => False
private theorem entryMatch_mono {front:ByteArray} {openings:Array ByteArray} {view extra:ByteArray}
    {out:ByteArray} {e₁ e₂:NV} (hvf:front.size≤view.size) (h:EntryMatch front openings view e₁ e₂) :
    EntryMatch front (openings.push out) (view ++ extra) e₁ e₂:=by
  match e₁,e₂,h with
  | .rd o w,.rd pos _,⟨rfl,hrf,hle,hve⟩ =>
    refine ⟨rfl,hrf,hle,?_⟩
    have hvs:pos + w≤view.size:=by omega
    rw [extract_append_prefix view extra (Nat.le_add_right _ _) hvs,hve]
  | .draw _,.draw _,h => exact h
  | .cap _ _,.cap _ _,h => exact h
  | .rows i _ _ _ lb _,.rows _ _ _ _ _ _,⟨rfl,rfl,rfl,rfl,rfl,f,out',hf,ho,hos⟩ =>
    have hi:i < openings.size:=by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at ho
      cases ho
    refine ⟨rfl,rfl,rfl,rfl,rfl,f,out',hf,?_,?_⟩
    · rw [← ho]; simp [Array.getElem?_push,hi]; intro h; omega
    · refine forall₂_imp (fun _ _ hab => ?_) hos
      refine ⟨hab.1,hab.2.1,by rw [ByteArray.size_append]; omega,?_⟩
      rw [extract_append_prefix view extra (Nat.le_add_right _ _) hab.2.2.1]
      exact hab.2.2.2
private theorem entryMatch_draw_iff {front:ByteArray} {openings:Array ByteArray} {view:ByteArray}
    {e₁ e₂:NV} (h:EntryMatch front openings view e₁ e₂) :
    ∀ d,e₁ = .draw d↔e₂ = .draw d:=by
  intro d
  match e₁,e₂,h with
  | .rd _ _,.rd _ _,_ => simp
  | .draw _,.draw _,h => subst h; simp
  | .cap _ _,.cap _ _,_ => simp
  | .rows _ _ _ _ _ _,.rows _ _ _ _ _ _,_ => simp
private theorem forall₂_drop {α β:Type} {R:α→β→Prop} :
    ∀ (n:Nat) {l₁:List α} {l₂:List β},List.Forall₂ R l₁ l₂→List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0,_,_,h => h
  | _ + 1,[],[],_ => List.Forall₂.nil
  | n + 1,_ :: _,_ :: _,List.Forall₂.cons _ hr => forall₂_drop n hr
private theorem takeRound_eq_none_or_some {R:NV→NV→Prop}
    (hD : ∀ a b,R a b → ∀ d,a = .draw d↔b = .draw d) :
    ∀ {l₁ l₂:List NV},List.Forall₂ R l₁ l₂ →
      (L2Recover.takeRound l₁=none∧L2Recover.takeRound l₂=none) ∨
      ∃ r rest₁ rest₂,L2Recover.takeRound l₁=some (r,rest₁) ∧
        L2Recover.takeRound l₂=some (r,rest₂)∧List.Forall₂ R rest₁ rest₂
  | [],[],_ => Or.inl ⟨rfl,rfl⟩
  | [a₁],[a₂],_ => Or.inl ⟨by cases a₁ <;> rfl,by cases a₂ <;> rfl⟩
  | a₁ :: b₁ :: r₁,a₂ :: b₂ :: r₂,List.Forall₂.cons ha (List.Forall₂.cons hb hr) => by
    cases a₁ with
    | draw d₁ =>
      have ha₂:a₂ = .draw d₁:=(hD _ _ ha d₁).mp rfl
      subst ha₂
      cases b₁ with
      | draw d₂ =>
        have hb₂:b₂ = .draw d₂:=(hD _ _ hb d₂).mp rfl
        subst hb₂
        exact Or.inr ⟨_,_,_,rfl,rfl,forall₂_drop 5 hr⟩
      | rd _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl,rfl⟩
      | cap _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl,rfl⟩
      | rows _ _ _ _ _ _ =>
        cases b₂ with
        | draw d₂ => exact absurd ((hD _ _ hb d₂).mpr rfl) (by simp)
        | _ => exact Or.inl ⟨rfl,rfl⟩
    | rd _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl,rfl⟩
    | cap _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl,rfl⟩
    | rows _ _ _ _ _ _ =>
      cases a₂ with
      | draw d₁ => exact absurd ((hD _ _ ha d₁).mpr rfl) (by simp)
      | _ => exact Or.inl ⟨rfl,rfl⟩
private theorem rowTailOf_of_forall₂ {front:ByteArray} {openings:Array ByteArray} {view:ByteArray}
    {acc₁ acc₂:List NV} (h:List.Forall₂ (EntryMatch front openings view) acc₁ acc₂) (i:Nat) :
    rowTailOf front acc₁ i=rowTailOf front acc₂ i:=by
  unfold rowTailOf
  split
  · have hctx:L2Recover.buildCtx front acc₁=L2Recover.buildCtx front acc₂:=by
      unfold L2Recover.buildCtx
      rcases takeRound_eq_none_or_some (fun _ _ hab => entryMatch_draw_iff hab) (forall₂_drop 523 h)
        with ⟨e₁,e₂⟩ | ⟨r3,t3₁,t3₂,e₁,e₂,hr3⟩
      · rw [e₁,e₂]
      · rw [e₁,e₂]; dsimp only
        rcases takeRound_eq_none_or_some (fun _ _ hab => entryMatch_draw_iff hab) hr3
          with ⟨e₁,e₂⟩ | ⟨r2,t2₁,t2₂,e₁,e₂,hr2⟩
        · rw [e₁,e₂]
        · rw [e₁,e₂]; dsimp only
          rcases takeRound_eq_none_or_some (fun _ _ hab => entryMatch_draw_iff hab) hr2
            with ⟨e₁,e₂⟩ | ⟨r1,t1₁,t1₂,e₁,e₂,hr1⟩
          · rw [e₁,e₂]
          · rw [e₁,e₂]; dsimp only
            rcases takeRound_eq_none_or_some (fun _ _ hab => entryMatch_draw_iff hab) hr1
              with ⟨e₁,e₂⟩ | ⟨r0,_,_,e₁,e₂,_⟩
            · rw [e₁,e₂]
            · rw [e₁,e₂]
    rw [hctx]
  · rfl
private structure FastMatch (front:ByteArray) (s:Driver) (sf:DriverFast):Prop where
  off:s.cursor.off=sf.off
  buf:s.cursor.buf=sf.buf
  st:s.cursor.st=sf.st
  caps:s.cursor.caps=sf.caps
  ps:s.cursor.ps=sf.ps
  nr:s.cursor.nr=sf.nr
  read:s.read=sf.read
  sizes:s.openings.toList.map ByteArray.size=sf.openSizes.toList
  viewPre:front.size≤sf.view.size∧sf.view.extract 0 front.size=front
  acc:List.Forall₂ (EntryMatch front s.openings sf.view) s.cursor.acc sf.fastAcc
private def StepEq (front:ByteArray) (p:Step) (q:StepFast):Prop :=
  ∀ k kf,(∀ s sf,FastMatch front s sf→(k s).bind (fun r => .ret r.isSome)=kf sf) →
    ∀ s sf,FastMatch front s sf→(p s k).bind (fun r => .ret r.isSome)=q sf kf
private theorem walk_stepEq (front:ByteArray) (levs:List Lev) (actions:List Lvm6.V.Item) :
    StepEq front ((primitives front levs).walk levs actions) ((primitivesFast front levs).walk levs actions):=by
  refine Schedule.walk (primitives front levs) (primitivesFast front levs) levs (StepEq front)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro k kf hk s sf hm; exact hk s sf hm
  · intro a b x y ha hb k kf hk; exact ha _ _ (hb k kf hk)
  · intro w k kf hk s sf hm
    simp only [primitives,primitivesFast,hm.off,readField_eq_pos]
    cases hp:readFieldPos front.size sf.off w with
    | none => rfl
    | some pos =>
      simp only [Option.map_some]
      have hle:=readFieldPos_bounds hp
      have hrf:readField front sf.off w=some (front.extract pos (pos + w)):=by
        rw [readField_eq_pos,hp]; rfl
      refine hk _ _ ⟨rfl,by rw [hm.buf,pushSlice_eq],hm.st,hm.caps,hm.ps,
        by rw [hm.nr],hm.read,hm.sizes,hm.viewPre,List.Forall₂.cons ?_ hm.acc⟩
      exact ⟨rfl,hrf,hle,extract_of_prefix hm.viewPre.2 hle⟩
  · intro chk upd k kf hk s sf hm
    simp only [primitives,primitivesFast,hm.buf,hm.st]
    split
    · simp only [OProg.bind]
      congr 1
      funext a
      split
      · refine hk _ _ ⟨hm.off,rfl,rfl,hm.caps,by rw [hm.ps],hm.nr,hm.read,hm.sizes,hm.viewPre,
          List.Forall₂.cons rfl hm.acc⟩
      · rfl
    · rfl
  · intro ht wd k kf hk s sf hm
    simp only [primitives,primitivesFast,hm.off,readField_eq_pos]
    cases hp:readFieldPos front.size sf.off (32 * 2 ^ capOfL levs ht wd) with
    | none => rfl
    | some pos =>
      simp only [Option.map_some]
      refine hk _ _ ⟨rfl,by rw [hm.buf,pushSlice_eq],hm.st,by rw [hm.caps],
        hm.ps,hm.nr,hm.read,hm.sizes,hm.viewPre,List.Forall₂.cons ⟨rfl,rfl⟩ hm.acc⟩
  · intro k kf hk s sf hm
    exact hk _ _ ⟨hm.off,hm.buf,hm.st,hm.caps,rfl,hm.nr,hm.read,hm.sizes,hm.viewPre,hm.acc⟩
  · intro i k kf hk s sf hm
    have hsz:s.openings.size=sf.openSizes.size:=by
      have:=congrArg List.length hm.sizes
      simpa using this
    simp only [primitives,primitivesFast,hm.caps,hsz,hm.off,hm.ps,hm.read]
    cases hc:sf.caps[i]? with
    | none => rfl
    | some entry =>
      obtain ⟨co,ht,wd⟩:=entry
      cases hf:frames[i]? with
      | none => rfl
      | some f =>
        dsimp only
        split
        · rfl
        · rename_i hguard
          have hi:i=s.openings.size:=by omega
          have hstart:sf.off=f.start:=by omega
          rw [rowTailOf_of_forall₂ hm.acc i,OProg.bind_assoc]
          let lv:=capOfL levs ht wd
          let oc:=occL levs ht wd
          let lb:=8 * min oc wd
          let path:=ht - lv
          let recSz:=lb + 32 * path
          let tail:=rowTailOf front sf.fastAcc i
          refine oprog_bind_congr_holds (openCompressed_holds path 0 tail.bytes lb tail.fill sf.ps sf.read) ?_
          intro res hres
          cases res with
          | none => rfl
          | some batch =>
            obtain ⟨opened,next⟩:=batch
            rcases hres with ⟨hlen,hsibs⟩
            dsimp only
            split
            · rename_i hall
              have hall' : ∀ o∈opened,o.row.size=lb∧o.siblingsRev.length=path:=by
                intro o ho
                have hb:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall o ho)
                exact ⟨(of_decide_eq_true hb.1).1,hsibs o ho⟩
              have houtSz:(encodeOpenings opened).size=opened.length * recSz:=by
                rw [encodeOpenings_eq]
                exact records_length_pure lb path opened hall'
              rw [houtSz]
              split
              · rfl
              · rename_i hszOk
                have hview:pushRows sf.view opened=sf.view ++ concatRows opened:=pushRows_eq sf.view opened
                have hviewPre':front.size≤(pushRows sf.view opened).size ∧
                    (pushRows sf.view opened).extract 0 front.size=front:=by
                  rw [hview,ByteArray.size_append,
                    extract_append_prefix sf.view _ (Nat.zero_le _) hm.viewPre.1,hm.viewPre.2]
                  exact ⟨Nat.le_trans hm.viewPre.1 (Nat.le_add_right _ _),rfl⟩
                have hsizes':(s.openings.push (encodeOpenings opened)).toList.map ByteArray.size =
                    (sf.openSizes.push (opened.length * recSz)).toList:=by
                  simp [Array.toList_push,hm.sizes,houtSz]
                have haccOld:List.Forall₂
                    (EntryMatch front (s.openings.push (encodeOpenings opened)) (pushRows sf.view opened))
                    s.cursor.acc sf.fastAcc:=by
                  rw [hview]
                  exact forall₂_imp (fun _ _ he => entryMatch_mono hm.viewPre.1 he) hm.acc
                have hrowEntry:EntryMatch front (s.openings.push (encodeOpenings opened))
                    (pushRows sf.view opened)
                    (.rows i sf.ps wd oc lb ((List.range sf.ps.length).map fun row => sf.off + row * recSz))
                    (.rows i sf.ps wd oc lb ((List.range sf.ps.length).map fun row => sf.view.size + row * lb)):=by
                  refine ⟨rfl,rfl,rfl,rfl,rfl,f,encodeOpenings opened,hf,?_,?_⟩
                  · simp [hi]
                  · refine forall₂_map_range sf.ps.length fun r hr => ?_
                    have hro:r < opened.length:=by omega
                    have hlbRec:lb≤recSz:=Nat.le_add_right _ _
                    have hmul:(r + 1) * recSz≤opened.length * recSz :=
                      Nat.mul_le_mul_right recSz (by omega)
                    have hmulL:(r + 1) * lb≤opened.length * lb :=
                      Nat.mul_le_mul_right lb (by omega)
                    refine ⟨by omega,?_,?_,?_⟩
                    · rw [houtSz,hstart,Nat.add_sub_cancel_left]
                      have:r * recSz + recSz=(r + 1) * recSz:=by
                        rw [Nat.add_mul,Nat.one_mul]
                      omega
                    · rw [hview,ByteArray.size_append,concatRows_size lb opened (fun o ho => (hall' o ho).1)]
                      have:r * lb + lb=(r + 1) * lb:=by rw [Nat.add_mul,Nat.one_mul]
                      omega
                    · rw [hview,Nat.add_assoc,ByteArray.extract_append_size_add,
                        concatRows_extract_row lb opened (fun o ho => (hall' o ho).1) r hro,
                        hstart,Nat.add_sub_cancel_left,encodeOpenings_eq,
                        records_extract_row lb path opened hall' r hro]
                exact hk _ _ ⟨rfl,hm.buf,hm.st,rfl,rfl,hm.nr,rfl,
                  hsizes',hviewPre',List.Forall₂.cons hrowEntry haccOld⟩
            · rfl
private theorem entryMatch_sameBytes {front raw:ByteArray} {openings:Array ByteArray} {view:ByteArray}
    {hdr:Nat} (hhdr:hdr≤61944) (hr:Restored front raw openings.toList)
    (hv:front.size≤view.size∧view.extract 0 front.size=front)
    {acc₁ acc₂:List NV} (hacc:List.Forall₂ (EntryMatch front openings view) acc₁ acc₂) :
    SameBytes hdr raw view acc₁ acc₂:=by
  refine ⟨?_,?_⟩
  · have h1:=field_restored_at hr (i:=0) (start:=0) (stop:=61944) (dest:=0) (off:=0) (len:=hdr)
      (by simp [fieldSites]) (by decide) (by simpa using hhdr)
    simp only [Nat.zero_add,Nat.sub_zero] at h1
    have h2:view.extract 0 hdr=front.extract 0 hdr:=by
      simpa using extract_of_prefix hv.2 (pos:=0) (len:=hdr) (by rw [hr.1]; unfold frontBytes; omega)
    rw [h1,h2]
  · refine forall₂_imp (fun e₁ e₂ h => ?_) hacc
    match e₁,e₂,h with
    | .rd _ _,.rd _ _,⟨rfl,hrf,_,hve⟩ =>
      exact ⟨rfl,by rw [hve,(field_restored hr hrf).1]⟩
    | .draw _,.draw _,h => exact h
    | .cap _ _,.cap _ _,h => exact h
    | .rows i _ _ _ lb _,.rows _ _ _ _ _ _,⟨rfl,rfl,rfl,rfl,rfl,f,out,hf,ho,hos⟩ =>
      have ho':openings.toList[i]? = some out:=by simpa using ho
      have hp:=(payload_restored hr i hf ho').1
      refine ⟨rfl,rfl,rfl,rfl,rfl,forall₂_imp (fun o o' hao => ?_) hos⟩
      rw [hao.2.2.2,← hp,ByteArray.extract_extract]
      have eq1:f.start + (o - f.start)=o:=Nat.add_sub_of_le hao.1
      have eq2:f.start + (o - f.start + lb)=o + lb:=by omega
      rw [eq1,Nat.min_eq_left (by omega),eq2]
theorem verifyWithFast_eq (shape:VShape) (hhdr:hdrLen shape≤61944)
    (F:ByteArray→List NV→Bool) (hExt:ValExt (hdrLen shape) F)
    (vk c:Digest) (front payload:Proof) :
    (verifyWith shape F vk c front payload).bind (fun r => .ret r.isSome) =
      verifyWithFast shape F vk c front payload:=by
  unfold verifyWith verifyWithFast
  split
  · rename_i hsize
    dsimp only
    split
    · simp only [OProg.bind]
      congr 1; funext a₀
      congr 1; funext st
      refine walk_stepEq front shape.levs shape.sched (finish front F) (finishFast F) ?_ _ _ ?_
      · intro s sf hm
        unfold finish finishFast
        rw [hm.sizes,hm.off]
        split
        · rfl
        · rename_i hok
          have hsz:s.openings.toList.map ByteArray.size=[51504,31680,20416]:=by
            rw [hm.sizes]
            exact Classical.byContradiction fun h => hok (Or.inl h)
          have hr:Restored front (weave front s.openings) s.openings.toList :=
            ⟨hsize,hsz,by rw [Array.toArray_toList]⟩
          have hsb:=entryMatch_sameBytes hhdr hr hm.viewPre hm.acc
          have hfeq:=hExt _ _ _ _ hsb
          dsimp only [OProg.bind]
          rw [hfeq]
          cases F sf.view sf.fastAcc <;> rfl
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          ⟨Nat.le_refl _,ByteArray.extract_zero_size⟩,List.Forall₂.nil⟩
    · rfl
  · rfl
theorem verifyCompactFast_eq (shape:VShape) (hhdr:hdrLen shape≤61944)
    (F:ByteArray→List NV→Bool) (hExt:ValExt (hdrLen shape) F)
    (vk c:Digest) (packed:Proof) :
    (verifyCompact shape F vk c packed).bind (fun r => .ret r.isSome) =
      verifyCompactFast shape F vk c packed:=by
  unfold verifyCompact verifyCompactFast
  rw [expandFrontFast_eq]
  cases expandFront packed with
  | none => rfl
  | some front => exact verifyWithFast_eq shape hhdr F hExt vk c front _
end Multiproof.SmallCaps
end
