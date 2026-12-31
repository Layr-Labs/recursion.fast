-- Adapted from the maintained shared opening and replay proofs in SharedAcceptance and SharedHeader.
import PrivateAccepted

namespace Packed674.Columns14.Internal
open Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS Machine Machine.PolyLog Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem little_after (a b : ByteArray) (i : Nat) (h : i+8 ≤ b.size) :
    Layer.little (a++b) (a.size+i) 8 = Layer.little b i 8 := by
  let v : Vector UInt8 8 := Vector.ofFn fun j => b[i+j.val]!
  have hv (j : Nat) (hj : j < 8) : b[i+j]! = v[j] := by simp [v]
  rw [BEEP.little_vec_nat b i v hv]
  refine BEEP.little_vec_nat _ _ v ?_
  intro j hj
  rw [← hv j hj,getElem!_pos _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega),getElem!_pos b _ (by omega)]
  congr 1
  omega

private theorem read_after (d : Digest) (b : ByteArray) (i : Nat) (h : i+16 ≤ b.size) :
    readE (digestBytes d ++ b) (32+i) = readE b i := by
  have n : (digestBytes d).size = 32 := d.size_toArray
  unfold readE
  rw [← n,Nat.add_assoc,little_after _ _ i (by omega),little_after _ _ (i+8) (by omega)]

theorem source_tail {pi high : Proof} {L : Log} {st tag : Digest}
    (fits : tokenAt+32 ≤ pi.size) (clean : ¬FullBad L)
    (logged : (taggedQuery (digestBytes st ++ high) (pi.extract tokenAt (tokenAt+32))).runLog L =
      some (some tag)) :
    Source 2 pi L (tailPoly high) := by
  have h := source_of_taggedQuery fits (Bip.nodup_snd_of_not_fullBad clean) logged
  have n := (taggedQuery_log logged).2.1
  rw [ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray] at n
  rw [Source,ite_eq_left rfl] at h ⊢
  obtain ⟨len,nd,j,sz,tok,read⟩ := h
  refine ⟨len,nd,j,sz,tok,fun i hi => (read i hi).trans ?_⟩
  unfold highE tailPoly terminalPad
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn,
    getElem!_pos _ i (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  simp only [hi,ite_true]
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn,
    read_after _ _ _ (by omega)]

theorem accepted_source {L : Log} {vk c : Digest} {pi : Proof}
    (clean : ¬FullBad L) (h : (verify vk c pi).runLog L = some true) :
    ∃ high, ∃ ss : Array Packed674.Sample, ∃ st tag, Source 2 pi L (tailPoly high) ∧
      (taggedQuery (digestBytes st ++ high) (pi.extract tokenAt (tokenAt+32))).runLog L =
        some (some tag) ∧
      highBlock high 1552 = true ∧ ss.size = 9 ∧
      (∀ a ∈ ss, terminalCheck a (tailPoly high) = true) := by
  obtain ⟨fits,logical,front,a,st,u,initial,last,r,eq,t,_,_,_,_,_,_,_,_,_,_,opened,_⟩ :=
    accepted_opening h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ending⟩ := opened
  obtain ⟨cs,ss,y,v,raw,w,coeffs,tag,out,_,ok,_,_,_,nz,all,logged,_⟩ := ending
  exact ⟨_,ss,v.st,tag,source_tail fits clean logged,logged,nz,ok.2.2,all⟩

open Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
open Lvm.Bip LeanVM.Parameters

/-- Acceptance fixes the last polynomial in the actual replay machine. -/
theorem accepted_load {L : Log} {vk c : Digest} {pi : Proof}
    (clean : ¬FullBad L) (h : (verify vk c pi).runLog L = some true)
    (r : Layer.Reader c pi L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (PolyLog.load 2) s
    Inv t.M ∧ ∃ high, ∃ ss : Array Packed674.Sample, ∃ st tag,
      (taggedQuery (digestBytes st ++ high) (pi.extract tokenAt (tokenAt+32))).runLog L =
        some (some tag) ∧ highBlock high 1552 = true ∧ ss.size = 9 ∧
      (∀ a ∈ ss, terminalCheck a (tailPoly high) = true) ∧
      (∀ i < 101, rdE2 t.M (highBase 2+2*i) = highE (tailPoly high) i) ∧
      ∀ z, regs ≤ z → (z < highBase 2 ∨ highBase 2+202 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨high,ss,st,tag,source,logged,nz,size,checks⟩ := accepted_source clean h
  obtain ⟨inv,loaded,frame⟩ := source.read r s hs hz
  exact ⟨inv,high,ss,st,tag,logged,nz,size,checks,loaded,frame⟩
end Packed674.Columns14.Internal

/-! ## Draws made by an accepted trial proof -/

namespace Packed674.Columns14.Internal
open Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}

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

def DrawReceipt (L : Log) (l : Layer) : Prop :=
  ∃ root cs poly c v t, Drawn L l root cs poly c v t

theorem early_draw {l : Layer} {s z : PartialOpening} (h : EarlyTrace L l s c z t) :
    DrawReceipt L l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,auth,_⟩ := h
  exact ⟨_,_,_,_,_,_,rows_trace auth⟩

theorem accepted_draws {vk stmt : Digest} {pi : Proof}
    (h : (verify vk stmt pi).runLog L = some true) (l : Layer) : DrawReceipt L l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,opened,_⟩ := accepted_opening h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,first,middle,ending⟩ := opened
  cases l with
  | first => exact early_draw first
  | middle => exact early_draw middle
  | last =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,auth,_⟩ := ending
    exact ⟨_,_,_,_,_,_,rows_trace auth⟩
end Packed674.Columns14.Internal
