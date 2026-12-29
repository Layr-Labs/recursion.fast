import ProjectedChoice
import Lvm6VDrive
namespace Lvm6.ProjectedOrigin
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedPending ProjectedParser
open Lvm.FS (Bytes)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4100
inductive Origin where
  | front
  | nonce (t:Ticket)
inductive Anchor (P:Log):Origin→ℕ→Digest→Prop where
  | start {d} (h:(Lvm6.V.q0Q,d)∈P):Anchor P .front 1 d
  | nonce {q d t prev p} (h:(q,d)∈P) (hf:frame P q t prev p) :
      Anchor P (.nonce t) 0 d
  | next {o n q d} (old:Anchor P o n (previous q)) (h:(q,d)∈P)
      (hq:select q = .chain):Anchor P o (n+1) d
def gate (P:Log) (q:ByteArray) (n:ℕ) :=
  select q = .chain∧Anchor P .front n (previous q)
def terminal (P:Log) (q:ByteArray) (t:Ticket) (n:ℕ) :=
  select q = .chain∧Anchor P (.nonce t) n (previous q)
theorem first:select V.q0Q = .other:=by
  have h:V.q0Q.size=7:=rfl
  simp [select,h,p17Len,pqLen]
theorem as_nonce {P:Log} {q:ByteArray} {t:Ticket} {prev:Digest} {p:Bytes}
    (h:frame P q t prev p):select q = .coin .nonce:=by
  obtain ⟨_,_,_,d,i,hi,rfl,_⟩:=h
  exact select_nonce d hi
theorem same {P:Log} {d:Digest} {q q':ByteArray} (hc : ¬Bad P)
    (h:(q,d)∈P) (h':(q',d)∈P):q=q':=by
  have hn:(P.map Prod.snd).Nodup:=by by_contra hn; exact hc (.inr (.inl hn))
  exact congrArg Prod.fst (List.inj_on_of_nodup_map hn h h' rfl)
theorem Anchor.unique {P:Log} {d:Digest} {o p:Origin} {n m:ℕ} (hc : ¬Bad P)
    (a:Anchor P o n d) (b:Anchor P p m d):o=p∧n=m:=by
  induction a generalizing p m with
  | start h =>
    cases b with
    | start => exact ⟨rfl,rfl⟩
    | nonce h' hf =>
      have hq:=as_nonce hf
      rw [same hc h' h,first] at hq
      contradiction
    | next _ h' hq =>
      rw [same hc h' h,first] at hq
      contradiction
  | nonce h hf =>
    cases b with
    | start h' =>
      have hq:=as_nonce hf
      rw [same hc h h',first] at hq
      contradiction
    | nonce h' hf' =>
      have he:=same hc h h'
      cases he
      exact ⟨congrArg Origin.nonce (frame_unique hc hf hf').1,rfl⟩
    | next _ h' hq =>
      rw [same hc h' h,as_nonce hf] at hq
      contradiction
  | next old h hq ih =>
    cases b with
    | start h' =>
      rw [same hc h h',first] at hq
      contradiction
    | nonce h' hf =>
      rw [same hc h h',as_nonce hf] at hq
      contradiction
    | next old' h' _ =>
      rw [same hc h' h] at old'
      obtain ⟨he,hn⟩:=ih old'
      exact ⟨he,congrArg Nat.succ hn⟩
theorem Anchor.mono {P L:Log} {o:Origin} {n:ℕ} {d:Digest}
    (h:Anchor P o n d) (hh : ∀ z∈P,z∈L):Anchor L o n d:=by
  induction h with
  | start h => exact .start (hh _ h)
  | @nonce q d t prev p h hf =>
    refine .nonce (prev:=prev) (p:=p) (hh _ h) ?_
    obtain ⟨hp,l,u,z,i,hi,he,hz⟩:=hf
    exact ⟨hp,l,u,z,i,hi,he,hh _ hz⟩
  | next _ h hq ih => exact .next ih (hh _ h) hq
theorem gate_unique {P:Log} {q:ByteArray} {n m:ℕ} (hc : ¬Bad P)
    (a:gate P q n) (b:gate P q m):n=m :=
  (a.2.unique hc b.2).2
theorem disjoint {P:Log} {q:ByteArray} {t:Ticket} {n m:ℕ} (hc : ¬Bad P)
    (a:gate P q n) (b:terminal P q t m):False:=by
  have he:=(a.2.unique hc b.2).1
  contradiction
theorem terminal_unique {P:Log} {q:ByteArray} {t u:Ticket} {n m:ℕ} (hc : ¬Bad P)
    (a:terminal P q t n) (b:terminal P q u m):t=u∧n=m:=by
  have h:=a.2.unique hc b.2
  exact ⟨Origin.nonce.inj h.1,h.2⟩
end
end Lvm6.ProjectedOrigin
