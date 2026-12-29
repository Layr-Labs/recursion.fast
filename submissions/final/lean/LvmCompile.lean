import RecursionFast.Library.Security
import LvmDslProg
import LvmFieldFacts
import RecursionFast.Contract.Relation
import TruncatedDigest
section
-- WP-5 (FS), reconciled at the PB merge (INT-1, BLUEPRINT §11 A15). This module only re-exports
-- WP-2's canonical definitions: `LeanVM.Parameters.K`/`E` (`LvmFields`), `instFintypeK`
-- (`LvmFieldFacts`), `VerifierProgram`, `bind` (`LvmDsl`) and `Word`, `WellShaped`, `Ev`, `commits`,
-- `answer`, `after`, `Reachable`, `Boundary`, `grindBits`, `esc`, `Cert` (`LvmDslProg`). The FS
-- compiler's modules import this one; nothing is declared here.
end
namespace Lvm.FS
open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof
open scoped NNReal
open Multiproof.TruncatedMerkle
abbrev Bytes:Type:=List UInt8
def qb (q:ByteArray):Bytes:=q.data.toList
def toQ (b:Bytes):ByteArray:=⟨b.toArray⟩
@[simp] theorem qb_toQ (b:Bytes):qb (toQ b)=b:=by simp [qb,toQ]
@[simp] theorem size_toQ (b:Bytes):(toQ b).size=b.length:=by
  simp [toQ,ByteArray.size]
theorem size_eq_length_qb (q:ByteArray):q.size=(qb q).length:=by
  cases q; simp only [qb,ByteArray.size,Array.length_toList]
theorem toQ_qb (q:ByteArray):toQ (qb q)=q:=by
  cases q; simp only [qb,toQ,Array.toArray_toList]
theorem toQ_injective:Function.Injective toQ:=fun a b h => by
  rw [← qb_toQ a,h,qb_toQ]
def dg (b:Bytes):Digest:=Vector.ofFn fun i => b.getD i 0
def win (q:ByteArray) (k:ℕ):Digest:=dg ((qb q).drop k)
def pathQuery (d sibling:Digest) (b:Nat):ByteArray :=
  if b=0 then toQ ((trimDigest d).toList ++ sibling.toList)
  else toQ (sibling.toList ++ (trimDigest d).toList)
@[simp] theorem pathQuery_size (d s:Digest) (b:Nat) :
    (pathQuery d s b).size=64:=by
  by_cases h:b=0 <;> simp [pathQuery,h]
def digestsOf (b:Bytes) (n:ℕ):List Digest:=(List.range n).map fun i => dg (b.drop (32 * i))
def rowOf (dec:Bytes→K) (w:ℕ) (b:Bytes):List K :=
  (List.range w).map fun i => dec ((b.drop (8 * i)).take 8)
@[simp] theorem length_rowOf (dec:Bytes→K) (w:ℕ) (b:Bytes):(rowOf dec w b).length=w:=by
  simp [rowOf]
def padRowOf (dec:Bytes→K) (wd oc:ℕ) (b:Bytes):List K :=
  List.replicate (wd - min oc wd) 0 ++ rowOf dec (min oc wd) b
@[simp] theorem length_padRowOf (dec:Bytes→K) (wd oc:ℕ) (b:Bytes) :
    (padRowOf dec wd oc b).length=wd:=by
  simp only [padRowOf,List.length_append,List.length_replicate,length_rowOf]
  omega
theorem padRowOf_full (dec:Bytes→K) {wd oc:ℕ} (h:wd≤oc) (b:Bytes) :
    padRowOf dec wd oc b=rowOf dec wd b:=by
  rw [padRowOf,Nat.min_eq_right h,Nat.sub_self,List.replicate_zero,List.nil_append]
structure CapI where
  ht:ℕ
  wd:ℕ
  lv:ℕ
  cap:List Digest
structure Scheme where
  Stmt:Type
  P:Stmt→VerifierProgram Bool
  enc:Stmt→Bytes
  enc_inj:Function.Injective enc
  hdr:Proof→Option (Stmt × Bytes)
  ok:Digest→Stmt→Bool
  capOf:ℕ→ℕ→ℕ
  q0:Bytes
  q0_short:q0.length < 32
  decE:Bytes→E
  decK:Bytes→K
  chal:Digest→E
  chal_sum : ∀ f:E→ℝ≥0,∑ a:Digest,f (chal a)=2 ^ 64 * ∑ c:E,f c
  occ:ℕ→ℕ→ℕ:=fun _ w => w
  rw:ℕ→ℕ:=fun _ => 24
  rw_pos : ∀ n,0 < rw n:=by intro _; decide
  rwX:Stmt→Option (ℕ→ℕ):=fun _ => none
def nReads (h:List Ev):ℕ:=h.countP fun e => match e with | .read _ => true | _ => false
@[simp] theorem nReads_nil:nReads []=0:=rfl
theorem nReads_append (h l:List Ev):nReads (h ++ l)=nReads h + nReads l:=List.countP_append ..
@[simp] theorem nReads_read (h:List Ev) (x:E):nReads (h ++ [.read x])=nReads h + 1:=by
  rw [nReads_append]; rfl
@[simp] theorem nReads_sample (h:List Ev) (c:E):nReads (h ++ [.sample c])=nReads h:=by
  rw [nReads_append]; rfl
@[simp] theorem nReads_commit (h:List Ev) (ht w:ℕ) (W:Word) :
    nReads (h ++ [.commit ht w W])=nReads h:=by
  rw [nReads_append]; rfl
@[simp] theorem nReads_query (h:List Ev) (rows:List (List K)) :
    nReads (h ++ [.query rows])=nReads h:=by
  rw [nReads_append]; rfl
namespace Scheme
variable (S:Scheme)
def rwAt (x:S.Stmt):ℕ→ℕ :=
  match S.rwX x with
  | none => S.rw
  | some r => fun n => max 1 (r n)
theorem rwAt_pos (x:S.Stmt) (n:ℕ):0 < S.rwAt x n:=by
  unfold rwAt
  cases S.rwX x with
  | none => exact S.rw_pos n
  | some r => exact Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
def atS (x:S.Stmt):Scheme:={ S with rw:=S.rwAt x,rw_pos:=S.rwAt_pos x }
@[simp] theorem atS_P (x:S.Stmt):(S.atS x).P=S.P:=rfl
theorem atS_eq (h:S.rwX=fun _ => none) (x:S.Stmt):S.atS x=S:=by
  cases S with
  | mk Stmt P enc enc_inj hdr ok capOf q0 q0_short decE decK chal chal_sum occ rw rw_pos rwX =>
    simp only at h; subst h; rfl
theorem atS_rw_of (x:S.Stmt) {r:ℕ→ℕ} (h:S.rwX x=some r) (hp : ∀ n,0 < r n):(S.atS x).rw=r:=by
  funext n; show S.rwAt x n=r n
  unfold rwAt; rw [h]; exact Nat.max_eq_right (hp n)
def Uniform:Prop := ∀ n,S.rw n=24
def capBytes (ht w:ℕ):ℕ:=32 * 2 ^ S.capOf ht w
def capI (ht w:ℕ) (b:Bytes):CapI :=
  ⟨ht,w,S.capOf ht w,digestsOf (b.take (S.capBytes ht w)) (2 ^ S.capOf ht w)⟩
def climb:ℕ→Digest→ℕ→Bytes→OProg (Option (Digest × Bytes))
  | 0,d,_,body => .ret (some (d,body))
  | n + 1,d,q,body =>
    if body.length < 32 then .ret none else
    .query (pathQuery d (dg body) (q % 2))
      fun d' => climb n d' (q / 2) (body.drop 32)
def lb (ci:CapI):ℕ:=8 * min (S.occ ci.ht ci.wd) ci.wd
def padRow (ci:CapI) (b:Bytes):List K:=padRowOf S.decK ci.wd (S.occ ci.ht ci.wd) b
@[simp] theorem length_padRow (ci:CapI) (b:Bytes):(S.padRow ci b).length=ci.wd :=
  length_padRowOf _ _ _ _
theorem padRow_of_full (ci:CapI) (b:Bytes) (h:S.occ ci.ht ci.wd=ci.wd) :
    S.padRow ci b=rowOf S.decK ci.wd b :=
  padRowOf_full _ (le_of_eq h.symm) _
theorem lb_of_full (ci:CapI) (h:S.occ ci.ht ci.wd=ci.wd):S.lb ci=8 * ci.wd:=by
  rw [lb,h,Nat.min_self]
def openOne (ci:CapI) (p:ℕ) (body:Bytes):OProg (Option (List K × Bytes)) :=
  if body.length < S.lb ci then .ret none else
  .query (toQ (body.take (S.lb ci))) fun d₀ =>
    (climb (ci.ht - ci.lv) d₀ (p % 2 ^ ci.ht) (body.drop (S.lb ci))).bind fun
      | some (top,rest) =>
        .ret (if ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]? = some top then
          some (S.padRow ci (body.take (S.lb ci)),rest) else none)
      | none => .ret none
def openAll (ci:CapI):List ℕ→Bytes→OProg (Option (List (List K) × Bytes))
  | [],body => .ret (some ([],body))
  | p :: ps,body => (S.openOne ci p body).bind fun
      | some (r,rest) => (openAll ci ps rest).bind fun
          | some (rs,rest') => .ret (some (r :: rs,rest'))
          | none => .ret none
      | none => .ret none
def run:VerifierProgram Bool→Digest→Bytes→List CapI→Bytes→OProg Bool
  | .ret b,_,_,_,body => .ret (b && body.isEmpty)
  | .fail,_,_,_,_ => .ret false
  | .grind _ _,_,_,_,_ => .ret false
  | .read k,st,buf,caps,body =>
    if body.length < 24 then .ret false else
    run (k (S.decE (body.take 24))) st (buf ++ body.take 24) caps (body.drop 24)
  | .sample k,st,buf,caps,body =>
    if 32 + buf.length≤queryCap then
      .query (toQ (st.toList ++ buf)) fun a => run (k (S.chal a)) a [] caps body
    else .ret false
  | .commit ht w k,st,buf,caps,body =>
    if body.length < S.capBytes ht w then .ret false else
    run k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | .query i ps k,st,buf,caps,body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (S.openAll ci ps body).bind fun
      | some (rows,rest) => run (k rows) st buf caps rest
      | none => .ret false
def runW:ℕ→VerifierProgram Bool→Digest→Bytes→List CapI→Bytes→OProg Bool
  | _,.ret b,_,_,_,body => .ret (b && body.isEmpty)
  | _,.fail,_,_,_,_ => .ret false
  | _,.grind _ _,_,_,_,_ => .ret false
  | n,.read k,st,buf,caps,body =>
    if body.length < S.rw n then .ret false else
    runW (n + 1) (k (S.decE (body.take (S.rw n)))) st (buf ++ body.take (S.rw n)) caps (body.drop (S.rw n))
  | n,.sample k,st,buf,caps,body =>
    if 32 + buf.length≤queryCap then
      .query (toQ (st.toList ++ buf)) fun a => runW n (k (S.chal a)) a [] caps body
    else .ret false
  | n,.commit ht w k,st,buf,caps,body =>
    if body.length < S.capBytes ht w then .ret false else
    runW n k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w))
  | n,.query i ps k,st,buf,caps,body =>
    match caps[i]? with
    | none => .ret false
    | some ci => (S.openAll ci ps body).bind fun
      | some (rows,rest) => runW n (k rows) st buf caps rest
      | none => .ret false
def seedQ (a₀:Digest) (x:S.Stmt):ByteArray:=toQ (a₀.toList ++ S.enc x)
def preOk (c:Digest) (x:S.Stmt):Bool:=S.ok c x && decide (32 + (S.enc x).length≤queryCap)
def V (c:Digest) (π:Proof):OProg Bool :=
  match S.hdr π with
  | none => .ret false
  | some (x,body) =>
    if S.preOk c x then
      .query (toQ S.q0) fun a₀ => .query (S.seedQ a₀ x) fun st => (S.atS x).runW 0 (S.P x) st [] [] body
    else .ret false
def findA (L:Log) (v:Digest):Option (ByteArray × Digest):=L.find? fun e => e.2=v
def findProjected (L:Log) (v:Digest):Option (ByteArray × Digest) :=
  L.find? fun e => decide (logicalAnswer e=v)
def child (q:ByteArray) (b:Nat):Digest :=
  trimDigest (if b=0 then win q 0 else win q 32)
def descendInner (L:Log):Nat→Digest→Nat→Option Digest
  | 0,v,_ => some v
  | n + 1,v,q => (findProjected L v).bind fun e =>
    if e.1.size=64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none
def descend (L:Log):Nat→Digest→Nat→Option Digest
  | 0,v,_ => some v
  | n + 1,v,q => (findA L v).bind fun e =>
    if e.1.size=64 then descendInner L n (child e.1 (q / 2 ^ n % 2)) q else none
def leafBytes (L:Log) (ci:CapI) (p:ℕ):Option Bytes :=
  (ci.cap[p % 2 ^ ci.ht / 2 ^ (ci.ht - ci.lv)]?).bind fun v =>
    (descend L (ci.ht - ci.lv) v (p % 2 ^ ci.ht)).bind fun d =>
      (if ci.ht - ci.lv=0 then findA L d else findProjected L d).map fun e => qb e.1
def wordOf (L:Log) (ci:CapI):Word:=fun p => S.padRow ci ((leafBytes L ci p).getD [])
theorem wellShaped_wordOf (L:Log) (ci:CapI):WellShaped ci.wd (S.wordOf L ci) :=
  fun _ => S.length_padRow _ _
section AtS
variable (x:S.Stmt)
@[simp] theorem atS_chal:(S.atS x).chal=S.chal:=rfl
@[simp] theorem atS_decE:(S.atS x).decE=S.decE:=rfl
@[simp] theorem atS_decK:(S.atS x).decK=S.decK:=rfl
@[simp] theorem atS_capOf:(S.atS x).capOf=S.capOf:=rfl
@[simp] theorem atS_occ:(S.atS x).occ=S.occ:=rfl
@[simp] theorem atS_capBytes:(S.atS x).capBytes=S.capBytes:=rfl
@[simp] theorem atS_capI:(S.atS x).capI=S.capI:=rfl
@[simp] theorem atS_lb:(S.atS x).lb=S.lb:=rfl
@[simp] theorem atS_padRow:(S.atS x).padRow=S.padRow:=rfl
@[simp] theorem atS_openOne:(S.atS x).openOne=S.openOne:=rfl
@[simp] theorem atS_openAll:(S.atS x).openAll=S.openAll:=by
  funext ci ps
  induction ps with
  | nil => rfl
  | cons p ps ih => funext body; simp only [openAll,ih,atS_openOne]
@[simp] theorem atS_wordOf:(S.atS x).wordOf=S.wordOf:=rfl
end AtS
def trun (L:Log):VerifierProgram Bool→Digest→Bytes→List CapI→Bytes→List Ev →
    Option (Bool × List Ev)
  | .ret b,_,_,_,body,h => some (b && body.isEmpty,h)
  | .fail,_,_,_,_,h => some (false,h)
  | .grind _ _,_,_,_,_,h => some (false,h)
  | .read k,st,buf,caps,body,h =>
    if body.length < S.rw (nReads h) then some (false,h) else
    trun L (k (S.decE (body.take (S.rw (nReads h))))) st (buf ++ body.take (S.rw (nReads h))) caps
      (body.drop (S.rw (nReads h))) (h ++ [.read (S.decE (body.take (S.rw (nReads h))))])
  | .sample k,st,buf,caps,body,h =>
    if 32 + buf.length≤queryCap then
      (L.find? fun e => e.1=toQ (st.toList ++ buf)).bind fun e =>
        trun L (k (S.chal e.2)) e.2 [] caps body (h ++ [.sample (S.chal e.2)])
    else some (false,h)
  | .commit ht w k,st,buf,caps,body,h =>
    if body.length < S.capBytes ht w then some (false,h) else
    trun L k st (buf ++ body.take (S.capBytes ht w)) (caps ++ [S.capI ht w body])
      (body.drop (S.capBytes ht w)) (h ++ [.commit ht w (S.wordOf L (S.capI ht w body))])
  | .query i ps k,st,buf,caps,body,h =>
    match caps[i]? with
    | none => some (false,h)
    | some ci => ((S.openAll ci ps body).runLog L).bind fun
      | some (rows,rest) => trun L (k rows) st buf caps rest (h ++ [.query rows])
      | none => some (false,h)
def Ex {Wit':Type} (ext:Digest→S.Stmt→List Ev→Wit') (c:Digest) (π:Proof) (L:Log) :
    Option Wit' :=
  match S.hdr π with
  | none => none
  | some (x,body) =>
    if S.preOk c x then
      (L.find? fun e => e.1=toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1=S.seedQ e₀.2 x).bind fun e₁ =>
      ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).bind fun r => if r.1 then some (ext c x r.2) else none
    else none
def LengthRule (fs leaf:List ℕ):Prop:=(∀ n∈fs,n≠64∧n∉leaf)∧64∉leaf
end Scheme
namespace OProgFacts
variable {α β:Type}
theorem runLog_bind (L:Log) (p:OProg α) (f:α→OProg β) :
    (p.bind f).runLog L=(p.runLog L).bind fun a => (f a).runLog L:=by
  induction p with
  | ret a => simp [OProg.bind,OProg.runLog]
  | query q k ih =>
    simp only [OProg.bind,OProg.runLog]
    cases L.find? (fun e => decide (e.1=q)) with
    | none => rfl
    | some e => simpa using ih e.2
end OProgFacts
namespace Scheme
variable (S:Scheme)
theorem runLog_runW (L:Log) : ∀ (p:VerifierProgram Bool) (st:Digest) (buf:Bytes)
    (caps:List CapI) (body:Bytes) (h:List Ev),
    (S.runW (nReads h) p st buf caps body).runLog L=(S.trun L p st buf caps body h).map Prod.fst:=by
  intro p
  induction p with
  | ret b => intros; simp [runW,trun,OProg.runLog]
  | fail => intros; simp [runW,trun,OProg.runLog]
  | grind _ _ _ => intros; simp [runW,trun,OProg.runLog]
  | read k ih =>
    intro st buf caps body h
    simp only [runW,trun]
    split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_read h]; exact ih _ _ _ _ _ _
  | sample k ih =>
    intro st buf caps body h
    simp only [runW,trun]
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1=toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => rw [← nReads_sample h (S.chal e.2)]; exact ih _ _ _ _ _ _
    · simp [OProg.runLog]
  | commit ht w k ih =>
    intro st buf caps body h
    simp only [runW,trun]
    split_ifs
    · simp [OProg.runLog]
    · rw [← nReads_commit h ht w (S.wordOf L (S.capI ht w body))]; exact ih _ _ _ _ _
  | query i ps k ih =>
    intro st buf caps body h
    simp only [runW,trun]
    cases caps[i]? with
    | none => simp [OProg.runLog]
    | some ci =>
      simp only
      rw [OProgFacts.runLog_bind]
      cases (S.openAll ci ps body).runLog L with
      | none => rfl
      | some r =>
        rcases r with _ | ⟨rows,rest⟩
        · simp [OProg.runLog]
        · rw [← nReads_query h rows]; exact ih rows _ _ _ _ _
theorem runW_eq_run (hU:S.Uniform) : ∀ (p:VerifierProgram Bool) (n:ℕ) (st:Digest) (buf:Bytes)
    (caps:List CapI) (body:Bytes),S.runW n p st buf caps body=S.run p st buf caps body:=by
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body
    simp only [runW,run,hU n]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro n st buf caps body
    simp only [runW,run]
    split_ifs
    · congr 1; funext a; exact ih _ _ _ _ _ _
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body
    simp only [runW,run]
    split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro n st buf caps body
    simp only [runW,run]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only
      congr 1; funext o
      rcases o with _ | ⟨rows,rest⟩
      · rfl
      · exact ih rows _ _ _ _ _
theorem runLog_run (hU:S.Uniform) (L:Log) (p:VerifierProgram Bool) (st:Digest) (buf:Bytes)
    (caps:List CapI) (body:Bytes) (h:List Ev) :
    (S.run p st buf caps body).runLog L=(S.trun L p st buf caps body h).map Prod.fst:=by
  rw [← S.runW_eq_run hU p (nReads h)]; exact S.runLog_runW L p st buf caps body h
theorem runLog_V (L:Log) (c:Digest) (π:Proof) :
    (S.V c π).runLog L=match S.hdr π with
      | none => some false
      | some (x,body) =>
        if S.preOk c x then
          (L.find? fun e => e.1=toQ S.q0).bind fun e₀ =>
          (L.find? fun e => e.1=S.seedQ e₀.2 x).bind fun e₁ =>
          ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).map Prod.fst
        else some false:=by
  unfold V
  rcases S.hdr π with _ | ⟨x,body⟩
  · rfl
  · simp only
    split_ifs
    · simp only [OProg.runLog]
      cases L.find? (fun e => decide (e.1=toQ S.q0)) with
      | none => rfl
      | some e₀ =>
        simp only [Option.bind_some]
        cases L.find? (fun e => decide (e.1=S.seedQ e₀.2 x)) with
        | none => rfl
        | some e₁ => exact (S.atS x).runLog_runW L _ _ _ _ _ []
    · rfl
end Scheme
end Lvm.FS
