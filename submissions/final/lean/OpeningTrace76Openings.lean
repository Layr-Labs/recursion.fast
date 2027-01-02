import OpeningTrace76Digits
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
open Columns14.Reader
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
theorem take_raw {b : ByteArray} {n : Nat} (h : Success L (takeBytes n false) c b t) :
    c.k + n ≤ c.pi.size ∧ b = c.pi.extract c.k (c.k+n) ∧ b.size = n ∧
      t = {c with k := c.k+n,pending := c.pending} := by
  unfold takeBytes at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨a,v,hg,h⟩ := success_bind h
  by_cases hn : c.k+n ≤ c.pi.size
  · simp only [guard,hn,ite_true] at hg
    change some (some PUnit.unit,c) = some (some a,v) at hg
    cases hg
    obtain ⟨_,w,hset,h⟩ := success_bind h
    change some (some PUnit.unit,{c with k := c.k+n,pending := c.pending}) =
      some (some _,w) at hset
    cases hset
    change some (some (c.pi.extract c.k (c.k+n)),_) = some (some b,t) at h
    cases h
    exact ⟨hn,rfl,by rw [ByteArray.size_extract]; omega,rfl⟩
  · simp only [guard,hn,ite_false] at hg
    change some (none,c) = some (some a,v) at hg
    cases hg
def Drawn (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) (c : Cursor) (v : Nat × Array Sample) (t : Cursor) : Prop :=
  ∃ nonce u ps d, Success L (takeBytes 8 false) c nonce u ∧
    (trialDraw l u.st nonce).runLog L = some (some (ps,d)) ∧ ps.length = queries l ∧
    (trialOpenRows l root cs poly u.k ps [] #[] {u with st := d}).runLog L = some (some v,t)
theorem rows_trace {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {v : Nat × Array Sample} (h : Success L (trialRows l root cs poly) c v t) :
    Drawn L l root cs poly c v t := by
  unfold trialRows at h
  obtain ⟨nonce,u,read,h⟩ := success_bind h
  obtain ⟨cur,w,got,h⟩ := success_bind h
  obtain ⟨hc,hw⟩ := cursor_ok got
  subst cur w
  obtain ⟨a,w,ask,h⟩ := success_bind h
  obtain ⟨draw,hw⟩ := success_oracle ask
  subst w
  cases a with
  | none => cases h
  | some a =>
    obtain ⟨ps,d⟩ := a
    obtain ⟨_,w,test,h⟩ := success_bind h
    obtain ⟨count,hw⟩ := guard_ok test
    subst w
    obtain ⟨_,w,upd,h⟩ := success_bind h
    change some (some (),{u with st := d}) = some (_,w) at upd
    cases upd
    obtain ⟨cur,w,got,h⟩ := success_bind h
    obtain ⟨hc,hw⟩ := cursor_ok got
    subst cur w
    exact ⟨nonce,u,ps,d,read,draw,count,h⟩
def Openings (L : Log) (l : Layer) (root : Digest) (cs : Pairs)
    (poly : Array FE2) (c : Cursor) (v : Nat × Array Sample) (t : Cursor) : Prop :=
  ∃ ps u, (trialDraw l c.st (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) ∧
    ps.length = queries l ∧ Evidence l root L cs poly ps u #[] v.2 ∧
    t.pi = c.pi ∧ v.1 = t.k-(c.k+8)
theorem openings {l : Layer} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {v : Nat × Array Sample} (h : Success L (trialRows l root cs poly) c v t) :
    Openings L l root cs poly c v t := by
  obtain ⟨nonce,u,ps,d,read,draw,len,opened⟩ := rows_trace h
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨st,pi,hsize⟩ := rows_state opened
  refine ⟨ps,_,?_,len,(trialOpenRows_valid opened).2,pi,?_⟩
  · rw [st]; exact draw
  · dsimp only at hsize
    omega
end Trial.Entry.Opening.Trace.Auth
