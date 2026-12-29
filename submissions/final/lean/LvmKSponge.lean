import RecursionFast.Library.KeccakFast
import RecursionFast.Contract.Signature
-- Copied from flock-recursive `FRKeccakSponge.lean` (stage K2-LS) for lvm (WP-8) as `LvmKSponge`; namespace FR.KSponge → Lvm.KSponge.


namespace Lvm
namespace KSponge
open RecursionFast RecursionFast.Keccak
def zeroSt:State:=Vector.replicate 25 0
def BlockPerm (sIn sOut:State):Prop:=sOut=keccakF sIn
def rateArr (m:ℕ→UInt8):Array UInt8:=Array.ofFn fun j:Fin rate => m j
def xorMsg (a:State) (m:ℕ→UInt8):State :=
  Vector.ofFn fun i => a[i] ^^^ blockLane (rateArr m) i
def stDigest (a:State):Digest :=
  ⟨((a.toList.flatMap fun w => (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8).take
    32).toArray,by simp [List.map_const']⟩
def spongeSt (P:List UInt8):ℕ→State
  | 0 => zeroSt
  | j + 1 => keccakF (Vector.ofFn fun i =>
      (spongeSt P j)[i] ^^^ blockLane ((P.drop (rate * j)).take rate).toArray i)
theorem absorb_spongeSt (P:List UInt8) :
    ∀ n j,absorb (spongeSt P j) (P.drop (rate * j)) n=spongeSt P (j + n):=by
  intro n
  induction n with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    rw [absorb,List.drop_drop,← Nat.mul_succ]
    have:keccakF (Vector.ofFn fun i =>
        (spongeSt P j)[i] ^^^ blockLane ((P.drop (rate * j)).take rate).toArray i) =
        spongeSt P (j + 1):=rfl
    rw [this,ih (j + 1)]
    congr 1
    (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | omega)
theorem keccakDigest_sponge (msg:List UInt8) :
    keccakDigest msg=stDigest (spongeSt (pad msg) ((pad msg).length / rate)):=by
  have h:=absorb_spongeSt (pad msg) ((pad msg).length / rate) 0
  rw [Nat.mul_zero,List.drop_zero,Nat.zero_add] at h
  simp only [keccakDigest,keccak256,stDigest]
  rw [← h]
  rfl
def nBlk (L:ℕ):ℕ:=L / rate + 1
def padAt (L p:ℕ):UInt8 :=
  if p=L then (if L % rate=rate - 1 then 0x81 else 0x01)
  else if p % rate=rate - 1 then 0x80 else 0
theorem pad_length_eq (msg:List UInt8):(pad msg).length=rate * nBlk msg.length:=by
  have h:=Nat.mod_lt msg.length (show 0 < rate by decide)
  have hp:(pad msg).length=msg.length + (rate - msg.length % rate):=by
    simp only [pad]
    split <;> simp_all [rate]; omega
  have:=Nat.div_add_mod msg.length rate
  rw [hp,nBlk,Nat.mul_succ]
  (clear * - h this; omega)
theorem pad_div (msg:List UInt8):(pad msg).length / rate=nBlk msg.length:=by
  rw [pad_length_eq,Nat.mul_div_cancel_left _ (by decide)]
theorem pad_getD_lt (msg:List UInt8) {p:ℕ} (hp:p < msg.length) :
    (pad msg).getD p 0=msg.getD p 0:=by
  simp only [pad,List.getD_eq_getElem?_getD,List.getElem?_append_left hp]
theorem pad_getD_ge (msg:List UInt8) {p:ℕ} (h1:msg.length≤p)
    (h2:p < rate * nBlk msg.length):(pad msg).getD p 0=padAt msg.length p:=by
  set L:=msg.length with hL
  simp only [pad,List.getD_eq_getElem?_getD,List.getElem?_append_right h1,← hL,padAt,
    List.cons_append]
  simp only [nBlk] at h2
  have r:rate=136:=rfl
  generalize rate=R at *
  subst r
  have hm:=Nat.mod_lt L (show 0 < 136 by decide)
  have hd:=Nat.div_add_mod L 136
  by_cases hr:136 - L % 136=1
  ·
    rw [ite_eq_left hr]
    have hp:p=L:=by (clear * - h1 h2 hr; omega)
    subst hp
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,ite_true]
    rw [ite_eq_left (by (clear * - hm hr; omega))]
  · rw [ite_eq_right hr]
    rcases Nat.eq_or_lt_of_le h1 with hp | hp
    · subst hp
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,ite_true]
      rw [ite_eq_right (by (clear * - hr; omega))]
    · rw [ite_eq_right (by (clear * - hp; omega))]
      obtain ⟨k,hk⟩ : ∃ k,p - L=k + 1:=⟨p - L - 1,by (clear * - hp; omega)⟩
      rw [hk,List.getElem?_cons_succ]
      by_cases hl:p % 136=136 - 1
      · rw [ite_eq_left hl,List.getElem?_append_right (by simp; (clear * - hp hk hl; omega)),
          show k - (List.replicate (136 - L % 136 - 2) (0:UInt8)).length=0 by simp; (clear * - h2 hp hk hl; omega)]
        rfl
      · rw [ite_eq_right hl,List.getElem?_append_left (by simp; (clear * - h2 hp hk hl; omega)),
          List.getElem?_replicate,ite_eq_left (by (clear * - h2 hp hk hl; omega))]
        rfl
theorem blockLane_congr {a b:Array UInt8} (h : ∀ q,a.getD q 0=b.getD q 0) (i:ℕ) :
    blockLane a i=blockLane b i:=by
  simp only [blockLane,h]
theorem rateArr_getD (m:ℕ→UInt8) (q:ℕ) :
    (rateArr m).getD q 0=if q < rate then m q else 0:=by
  unfold rateArr
  rw [Array.getD_eq_getD_getElem?]
  by_cases hq:q < rate
  · rw [ite_eq_left hq,Array.getElem?_ofFn,dite_eq_left hq]; rfl
  · rw [ite_eq_right hq,Array.getElem?_ofFn,dite_eq_right hq]; rfl
theorem xorMsg_eq_block (a:State) (m:ℕ→UInt8) (P:List UInt8) (j:ℕ)
    (hm : ∀ q < rate,m q=P.getD (rate * j + q) 0) :
    xorMsg a m=Vector.ofFn fun i => a[i] ^^^ blockLane ((P.drop (rate * j)).take rate).toArray i:=by
  have h : ∀ q,(rateArr m).getD q 0=((P.drop (rate * j)).take rate).toArray.getD q 0:=by
    intro q
    rw [rateArr_getD]
    by_cases hq:q < rate
    · rw [ite_eq_left hq,hm q hq]
      simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD,hq]
    · rw [ite_eq_right hq]
      simp [Array.getD_eq_getD_getElem?,hq]
  simp only [xorMsg,blockLane_congr h]
theorem absorb_pad (msg:List UInt8) (m:ℕ→ℕ→UInt8) (sIn sOut:ℕ→State)
    (hstart:sIn 0=zeroSt)
    (hperm : ∀ i < nBlk msg.length,BlockPerm (xorMsg (sIn i) (m i)) (sOut i))
    (hlink : ∀ i,i + 1 < nBlk msg.length→sIn (i + 1)=sOut i)
    (hm : ∀ i < nBlk msg.length,∀ q < rate,m i q=(pad msg).getD (rate * i + q) 0) :
    stDigest (sOut (nBlk msg.length - 1))=keccakDigest msg:=by
  set N:=nBlk msg.length with hN
  have key : ∀ i < N,sIn i=spongeSt (pad msg) i∧sOut i=spongeSt (pad msg) (i + 1):=by
    intro i
    induction i with
    | zero =>
      intro h0
      refine ⟨hstart,?_⟩
      rw [show sOut 0=_ from hperm 0 h0,hstart,xorMsg_eq_block _ _ _ 0 (hm 0 h0)]
      rfl
    | succ i ih =>
      intro hi
      have hin:sIn (i + 1)=spongeSt (pad msg) (i + 1):=by
        rw [hlink i hi,(ih (by (clear * - hi; omega))).2]
      refine ⟨hin,?_⟩
      rw [show sOut (i + 1)=_ from hperm _ hi,hin,xorMsg_eq_block _ _ _ _ (hm _ hi)]
      rfl
  have hN1:N - 1 + 1=N:=by simp [hN,nBlk]
  rw [(key _ (by (clear * - hN1; omega))).2,hN1,keccakDigest_sponge,pad_div]
theorem absorb_pad_complete (msg:List UInt8) :
    let m:ℕ→ℕ→UInt8:=fun i q => (pad msg).getD (rate * i + q) 0
    let sIn:ℕ→State:=spongeSt (pad msg)
    let sOut:ℕ→State:=fun i => spongeSt (pad msg) (i + 1)
    sIn 0=zeroSt∧(∀ i,BlockPerm (xorMsg (sIn i) (m i)) (sOut i)) ∧
      (∀ i,sIn (i + 1)=sOut i) ∧ ∀ i,∀ q < rate,m i q=(pad msg).getD (rate * i + q) 0:=by
  refine ⟨rfl,fun i => ?_,fun _ => rfl,fun _ _ _ => rfl⟩
  rw [BlockPerm,xorMsg_eq_block _ _ _ i (fun _ _ => rfl)]
  rfl
def streamOf (m:ℕ→ℕ→UInt8) (L:ℕ):List UInt8 :=
  List.ofFn fun p:Fin L => m (p / rate) (p % rate)
theorem streamOf_length (m:ℕ→ℕ→UInt8) (L:ℕ):(streamOf m L).length=L:=by
  simp [streamOf]
theorem streamOf_getD (m:ℕ→ℕ→UInt8) (L:ℕ) {p:ℕ} (hp:p < L) :
    (streamOf m L).getD p 0=m (p / rate) (p % rate):=by
  simp [streamOf,List.getD_eq_getElem?_getD,hp]
def PadOk (m:ℕ→ℕ→UInt8) (L:ℕ):Prop :=
  ∀ p,L≤p→p < rate * nBlk L→m (p / rate) (p % rate)=padAt L p
theorem absorb_sound (L:ℕ) (m:ℕ→ℕ→UInt8) (sIn sOut:ℕ→State)
    (hstart:sIn 0=zeroSt)
    (hperm : ∀ i < nBlk L,BlockPerm (xorMsg (sIn i) (m i)) (sOut i))
    (hlink : ∀ i,i + 1 < nBlk L→sIn (i + 1)=sOut i)
    (hpad:PadOk m L) :
    stDigest (sOut (nBlk L - 1))=keccakDigest (streamOf m L):=by
  have hl:=streamOf_length m L
  have h:=absorb_pad (streamOf m L) m sIn sOut hstart (by rw [hl]; exact hperm)
    (by rw [hl]; exact hlink) ?_
  · rwa [hl] at h
  rw [hl]
  intro i hi q hq
  have hpq:(rate * i + q) / rate=i∧(rate * i + q) % rate=q:=by
    simp only [rate] at hq ⊢; (clear * - hq; omega)
  rcases Nat.lt_or_ge (rate * i + q) L with hlt | hge
  · rw [pad_getD_lt _ (by rw [hl]; exact hlt),streamOf_getD _ _ hlt,hpq.1,hpq.2]
  · rw [pad_getD_ge _ (by rw [hl]; exact hge) (by rw [hl]; simp only [nBlk,rate] at *; (clear * - hi hpq; omega)),hl,
      ← hpad _ hge (by simp only [nBlk,rate] at *; (clear * - hi hpq; omega)),hpq.1,hpq.2]
theorem absorb_one (msg:List UInt8) (hL:msg.length < rate) (m:ℕ→UInt8) (sOut:State)
    (hmsg : ∀ q < msg.length,m q=msg.getD q 0)
    (hpad : ∀ q,msg.length≤q→q < rate→m q=padAt msg.length q)
    (hperm:BlockPerm (xorMsg zeroSt m) sOut) :
    stDigest sOut=keccakDigest msg:=by
  have hN:nBlk msg.length=1:=by simp only [nBlk,rate] at hL ⊢; (clear * - hL; omega)
  have:=absorb_pad msg (fun _ => m) (fun _ => zeroSt) (fun _ => sOut) rfl
    (fun _ _ => hperm) (fun i hi => by (clear * - hN hi; omega)) (fun i hi q hq => by
      obtain rfl:i=0:=by (clear * - hN hi; omega)
      rw [Nat.mul_zero,Nat.zero_add]
      rcases Nat.lt_or_ge q msg.length with h | h
      · rw [pad_getD_lt _ h,hmsg q h]
      · rw [pad_getD_ge _ h (by rw [hN]; simpa using hq),hpad q h hq])
  exact this
def padBlk (j:ℕ):UInt8:=if j=0 then 0x01 else if j=rate - 1 then 0x80 else 0
theorem absorb_whole (q:ℕ) (hq:0 < q) (m:ℕ→ℕ→UInt8) (sIn sOut:ℕ→State)
    (fIn fOut:State) (mF:ℕ→UInt8)
    (hstart:sIn 0=zeroSt)
    (hperm : ∀ i < q,BlockPerm (xorMsg (sIn i) (m i)) (sOut i))
    (hlink : ∀ i,i + 1 < q→sIn (i + 1)=sOut i)
    (hfin:fIn=sOut (q - 1)) (hmF : ∀ j < rate,mF j=padBlk j)
    (hpermF:BlockPerm (xorMsg fIn mF) fOut) :
    stDigest fOut=keccakDigest (streamOf m (rate * q)):=by
  have hN:nBlk (rate * q)=q + 1:=by
    simp only [nBlk]; rw [Nat.mul_div_cancel_left _ (by decide)]
  let m':ℕ→ℕ→UInt8:=fun i => if i < q then m i else mF
  let sIn':ℕ→State:=fun i => if i < q then sIn i else fIn
  let sOut':ℕ→State:=fun i => if i < q then sOut i else fOut
  have hs:streamOf m' (rate * q)=streamOf m (rate * q):=by
    simp only [streamOf,m']
    congr 1
    funext p
    rw [ite_eq_left (by have:=p.isLt; simp only [rate] at *; (clear * - hN this; omega))]
  have h:=absorb_sound (rate * q) m' sIn' sOut' (by simp [sIn',hq,hstart])
    (fun i hi => by
      rw [hN] at hi
      by_cases hiq:i < q
      · simpa [m',sIn',sOut',hiq] using hperm i hiq
      · simpa [m',sIn',sOut',hiq] using hpermF)
    (fun i hi => by
      rw [hN] at hi
      by_cases hiq:i + 1 < q
      · simp [sIn',sOut',hiq,show i < q by (clear * - hN hiq; omega),hlink i hiq]
      · have:i + 1=q:=by (clear * - hN hi hiq; omega)
        simp [sIn',sOut',hfin,← this])
    (fun p h1 h2 => by
      rw [hN] at h2
      have hpq:p / rate=q:=by simp only [rate] at *; (clear * - hN h1 h2; omega)
      simp only [m',hpq,lt_irrefl,ite_false]
      rw [hmF _ (Nat.mod_lt _ (by decide)),padBlk,padAt]
      by_cases h0:p=rate * q
      · subst h0
        simp [rate]
      · rw [ite_eq_right h0,ite_eq_right (by simp only [rate] at *; (clear * - hN hpq h0; omega))])
  rw [hN,Nat.add_sub_cancel] at h
  simpa [sOut',hs] using h
end KSponge
end Lvm
