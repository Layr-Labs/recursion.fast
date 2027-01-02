import S2TerminalXIR
import Batteries.Tactic.OpenPrivate

open private Packed674.S2.JointScan2L.init_loop from S2Scan
open private Packed674.S2.JointScan2L.run_loop from S2Scan

/-! ## S2PathSplit: Dyadic 2-layer `path2L_split` (`prefixWalk2L`, `prefixRow2L`), `batch_decode2L`
connecting `batch2L_sem` + `columns2L_sem` to `DecodedAt2L`, `TrialMatches2L.decode`, `JointScan2L`
frame lemmas, and 2-layer `Cascade2L` (`Carry2L`, `Start2L`, `scan_layer2L`). -/

namespace Packed674.S2.Path2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert Lvm6.Balanced
open LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.RowFold2L
open Packed674.S2.Decoder2L Packed674.S2.Install2L
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {c : Digest} {π : Proof} {L : Log}

/-! ### 1. Dyadic `fetch2L_split`, `walk2L_split`, `path2L_split` -/

def Missing2L (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest) : Prop :=
  ∀ k < r.cutoff, Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) ≠
    toWord (if i < l.sites then 0 else sortLeaf2L l) ::
      hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) :: packBytes t.toList

theorem fetch2L_missing (l : Layer2L) (r : Reader2L c π L) (p shift i : Nat)
    (hp : p < l.sites) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready2L r (l.leaf p) s) (t : Digest) (ht : Layer.target s = lanes t)
    (tag : UInt8) (htag : tag = trialTag2L l i)
    (st : Nat) (hst : st = if i < l.sites then 0 else sortLeaf2L l)
    (miss : Missing2L l r i t) :
    rd (semXIR (crTape c π L) (fetch2L l shift tag st r.base r.slot) s).M crOk = 0 := by
  subst tag st
  let I := crTape c π L
  let a := address2L l shift (trialTag2L l i)
  have wf := (address2L_static l shift (trialTag2L l i) 0).1
  have high := hframe I a s (by simp +decide [a, address2L, Lo, Prim.dst, crK, rHdr, regs])
  have fr : ∀ x ∈ [crSep, rQ0, rQ1, rQ2, rQ3], rd (semXIR I a s).M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z < regs) x hx
    · apply (address2L_static l shift (trialTag2L l i) 0).2.2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z ≠ crK) x hx
      · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z ≠ rHdr) x hx
  have hh := address2L_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < l.sites then 0 else sortLeaf2L l
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (Bip2L.packed_lookup_cases2L r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base + x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp), fr rQ1 (by simp), fr rQ2 (by simp), fr rQ3 (by simp)]; exact ht)).1 miss
  let v := semXIR I (seek2L l shift (trialTag2L l i) st r.base r.slot) s
  have hv : Inv v.M := inv_sem I (seek2L_static l shift _ st r.base r.slot 0).1 h.inv
  have hfd : rd v.M rFd = 0 := by unfold v seek2L; rw [semXIR_seq]; exact res
  rw [fetch2L, semXIR_seq, semXIR_ite, hfd, ite_eq_left rfl]
  change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
  rw [kc_blk_rd (by simp [Prim.dst, crOk]) I v hv.1]
  simp [kcEval, kcStep, upd]

def Matches2L (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest) (k : Nat) : Prop :=
  Bip2L.keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) =
    toWord (if i < l.sites then 0 else sortLeaf2L l) ::
      hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) :: packBytes t.toList

theorem matching_size2L (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) (h : Matches2L l r i t k) :
    L[k].1.size = if i < l.sites then 69 else l.payloadSize + 5 := by
  simp only [Matches2L, Bip2L.keyPrefixT, crTape, List.cons.injEq] at h
  have st := h.1
  rw [Bip2L.tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk] at st
  have ht := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := Bip2L.sortTagLen_lt L[k].1.size; omega),
      toNat_toWord (by split <;> cases l <;> decide)] at ht
  split at ht
  next hi =>
    rw [ite_eq_left hi]
    exact (Bip2L.sortTagLen_eq_mchg (st := 0) (by decide) _).mp ht
  next hi =>
    rw [ite_eq_right hi]
    have hm := (Bip2L.sortTagLen_eq_mchg (st := sortLeaf2L l) (by cases l <;> decide) _).mp ht
    cases l <;> exact hm

def keyMatch2L (l : Layer2L) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < l.sites then 69 else l.payloadSize + 5) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (trialTag2L l i) (l.idx * 2^29 + i) ∧
    lanes (trimMchg (l.width i) e.2) = packBytes t.toList)

def firstKey2L (l : Layer2L) (pre : Log) (i : Nat) (t : Digest) : Option (ByteArray × Digest) :=
  pre.find? (keyMatch2L l i t)

theorem matches2L_iff (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) :
    Matches2L l r i t k ↔ keyMatch2L l i t L[k] = true := by
  rw [keyMatch2L, decide_eq_true_eq]
  have helper (sz : L[k].1.size = if i < l.sites then 69 else l.payloadSize + 5) :
      Bip2L.mchgHdrKey (crTape c π L) (toWord (posE4 r.start L k)) = mchgHdr5OfQuery L[k].1 := by
    rw [crTape, Bip2L.mchgHdrKey_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,
      ite_eq_left (by rw [sz]; split <;> cases l <;> decide)]
  constructor
  · intro h
    have sz := matching_size2L l r i t hk h
    simp only [Matches2L, Bip2L.keyPrefixT, List.cons.injEq] at h
    exact ⟨sz, (helper sz).symm.trans h.2.1,
      (tape_answer2L c π L r.dom.hs r.dom.hq r.dom.ht hk l i h.2.1).symm.trans h.2.2⟩
  · rintro ⟨sz, hdr, ans⟩
    have key := (helper sz).trans hdr
    simp only [Matches2L, Bip2L.keyPrefixT, List.cons.injEq]
    refine ⟨?_, key, (tape_answer2L c π L r.dom.hs r.dom.hq r.dom.ht hk l i key).trans ans⟩
    rw [crTape, Bip2L.tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk, sz]
    split <;> cases l <;> rfl

theorem firstKey2L_hit (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < r.cutoff) (h : Matches2L l r i t k)
    (first : ∀ j < k, ¬ Matches2L l r i t j) :
    firstKey2L l (L.take r.cutoff) i t = some (L[k]'(lt_trans hk r.hc)) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(matches2L_iff l r i t _).mp h, k,
    by rw [List.length_take]; exact lt_min hk (lt_trans hk r.hc), List.getElem_take, ?_⟩
  intro j hj
  rw [List.getElem_take, Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun e => first j hj ((matches2L_iff l r i t _).mpr e)

theorem firstKey2L_miss (l : Layer2L) (r : Reader2L c π L) (i : Nat) (t : Digest)
    (miss : Missing2L l r i t) : firstKey2L l (L.take r.cutoff) i t = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact fun h => miss j (lt_min_iff.mp hj).1 ((matches2L_iff l r i t _).mpr h)

theorem seek2L_match (l : Layer2L) (r : Reader2L c π L) (p shift i : Nat)
    (hp : p < l.sites) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready2L r (l.leaf p) s) (t : Digest) (ht : Layer.target s = lanes t)
    (tag : UInt8) (htag : tag = trialTag2L l i)
    (st : Nat) (hst : st = if i < l.sites then 0 else sortLeaf2L l)
    (k : Nat) (hk : k < r.cutoff) (matchKey : Matches2L l r i t k)
    (first : ∀ j < k, ¬ Matches2L l r i t j) :
    let v := semXIR (crTape c π L) (seek2L l shift tag st r.base r.slot) s
    ∃ b < L.length, rd v.M rLo = toWord b ∧ rd v.M rFd = 1 ∧
      r.index b = toWord (posE4 r.start L k) := by
  subst tag st
  let I := crTape c π L
  let a := address2L l shift (trialTag2L l i)
  have wf := (address2L_static l shift (trialTag2L l i) 0).1
  have high := hframe I a s (by simp +decide [a, address2L, Lo, Prim.dst, crK, rHdr, regs])
  have fr : ∀ x ∈ [crSep, rQ0, rQ1, rQ2, rQ3], rd (semXIR I a s).M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z < regs) x hx
    · apply (address2L_static l shift (trialTag2L l i) 0).2.2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z ≠ crK) x hx
      · exact (by decide : ∀ z ∈ [crSep, rQ0, rQ1, rQ2, rQ3], z ≠ rHdr) x hx
  have hh := address2L_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < l.sites then 0 else sortLeaf2L l
  have bound : st ≤ 2 := by unfold st; split <;> cases l <;> decide
  have res := (Bip2L.packed_lookup_cases2L r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base + x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp), fr rQ1 (by simp), fr rQ2 (by simp), fr rQ3 (by simp)]; exact ht)).2
        k hk matchKey first
  rw [seek2L, semXIR_seq]
  exact res

theorem fetch2L_split (l : Layer2L) (r : Reader2L c π L) (p shift i : Nat)
    (hp : p < l.sites) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (t : Digest) (tag : UInt8) (htag : tag = trialTag2L l i)
    (st : Nat) (hst : st = if i < l.sites then 0 else sortLeaf2L l) :
    (firstKey2L l (L.take r.cutoff) i t = none ∧ ∀ s : St, Ready2L r (l.leaf p) s →
      Layer.target s = lanes t →
      rd (semXIR (crTape c π L) (fetch2L l shift tag st r.base r.slot) s).M crOk = 0) ∨
    ∃ k, ∃ hk : k < L.length, firstKey2L l (L.take r.cutoff) i t = some L[k] ∧
      L[k].1.size = (if i < l.sites then 69 else l.payloadSize + 5) ∧
      ∀ s : St, Ready2L r (l.leaf p) s → Layer.target s = lanes t →
        let u := semXIR (crTape c π L) (fetch2L l shift tag st r.base r.slot) s
        Ready2L r (l.leaf p) u ∧ rd u.M crX = toWord (posE4 r.start L k) ∧
          rd u.M crQn = toWord L[k].1.size := by
  by_cases miss : Missing2L l r i t
  · exact .inl ⟨firstKey2L_miss l r i t miss,
      fun s h ht => fetch2L_missing l r p shift i hp hshift hid s h t ht tag htag st hst miss⟩
  have ex : ∃ k, k < r.cutoff ∧ Matches2L l r i t k := by by_contra! h; exact miss h
  let k := Nat.find ex
  obtain ⟨hk, matchKey⟩ := Nat.find_spec ex
  have first : ∀ j < k, ¬ Matches2L l r i t j := fun j hj hm =>
    Nat.find_min ex hj ⟨lt_trans hj hk, hm⟩
  refine .inr ⟨k, lt_trans hk r.hc, firstKey2L_hit l r i t hk matchKey first,
    matching_size2L l r i t (lt_trans hk r.hc) matchKey, ?_⟩
  intro s h ht
  obtain ⟨b, hb, hlo, hfd, hix⟩ := seek2L_match l r p shift i hp hshift hid s h t ht tag htag st hst k hk matchKey first
  let I := crTape c π L
  let a := seek2L l shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek2L_static l shift tag st r.base r.slot 0).1
  have lo := (seek2L_static l shift tag st r.base r.slot 0).2.1
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP, crOk, crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP, crOk, crSep], x < regs) x hx
    · simp only [a, seek2L, Writes, not_or]
      refine ⟨(address2L_static l shift tag 0).2.2.2.2.2.2 x ?_ ?_,
        Bip2L.nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx <;>
        rcases hx with rfl | rfl | rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx, hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by unfold k; omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)), h.ix b hb, hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet, LoK, Prim.dst, regs, crK, crAd, crX, crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP, crOk, crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP, crOk, crSep], x < regs) x hx'
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx'
      rcases hx' with rfl | rfl | rfl <;> simp +decide [crGet, Writes, Prim.dst]
  dsimp only
  rw [fetch2L, semXIR_seq, semXIR_ite, hfd, ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm, ?_, (low' crSep (by simp)).trans h.sep, ?_,
    (low' crP (by simp)).trans h.position, (low' crOk (by simp)).trans h.ok⟩,
    hx, hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

theorem fetch2L_zero (l : Layer2L) (I : Array Word) (s : St) (hs : Inv s.M) (zero : rd s.M crOk = 0)
    (shift : Nat) (tag : UInt8) (st b slot : Nat) :
    rd (semXIR I (fetch2L l shift tag st b slot) s).M crOk = 0 := by
  let a := seek2L l shift tag st b slot
  let u := semXIR I a s
  have wf := (seek2L_static l shift tag st b slot 0).1
  have hu : Inv u.M := inv_sem I wf hs
  have hok : rd u.M crOk = 0 := by
    refine (frame I a s wf hs crOk (by decide) ?_).trans zero
    simp only [a, seek2L, Writes, not_or]
    exact ⟨(address2L_static l shift tag 0).2.2.2.2.2.2 crOk (by decide) (by decide),
      Bip2L.nw_lookMchgDyn _ _ _ (by decide) (by decide) (by decide)⟩
  rw [fetch2L, semXIR_seq, semXIR_ite]
  split
  · change rd (semXIR I (.blk [.const crOk 0]) u).M crOk = 0
    rw [kc_blk_rd (by simp [Prim.dst, crOk]) I u hu.1]
    simp [kcEval, kcStep, upd]
  · exact (frame I (crGet b) u cr_wf_get hu crOk (by decide)
      (by simp +decide [crGet, Writes, Prim.dst])).trans hok

theorem half_raw2L (r : Reader2L c π L) (s : St) (pos bit k : Nat) (h : Ready2L r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k)) (hs : 64 ≤ L[k].1.size) :
    Layer.target (semXIR (crTape c π L) (Layer.half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32) := by
  let I := crTape c π L
  let a := XIR.blk [.const crHc (toWord (bit + 1))]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a, WF, Prim.dst, crHc]) h.inv
  have rf (z : Nat) (hn : z ≠ crHc) : rd u.M z = rd s.M z := by
    simp [u, a, semXIR, runPrims, Prim.run, rd_set_ne, Ne.symm hn]
  have hc : rd u.M crHc = toWord (bit + 1) := by
    have := h.inv.1
    simp only [u, a, semXIR, runPrims, List.foldl, Prim.run, rd_set_self
      (show crHc < s.M.size by unfold crHc regs at *; omega)]
  have addr := cr_child_sem I u hm hp hb ((rf crX (by decide)).trans hx)
    ((rf crP (by decide)).trans h.position) hc
  have ht := r.dom.posE_lt hk
  unfold Layer.half Layer.target
  rw [semXIR_seq, semXIR_seq, cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega)]
  rfl

def prefixWalk2L (l : Layer2L) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d + 1 => do
    let t ← prefixWalk2L l pre p root (shift + 1) d
    let e ← firstKey2L l pre (l.leaf p / 2^(shift + 1)) t
    return if l.leaf p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32

def prefixRow2L (l : Layer2L) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← prefixWalk2L l pre p root 0 (l.leaf p).log2
  let e ← firstKey2L l pre (l.leaf p) t
  return l.expandPayload (e.1.extract 0 l.payloadSize)

theorem walk2L_split (l : Layer2L) (r : Reader2L c π L) (p : Nat) (hp : p < l.sites)
    (root : Digest) (shift d : Nat) (depth : shift + d = (l.leaf p).log2) :
    (prefixWalk2L l (L.take r.cutoff) p root shift d = none ∧ ∀ s : St, Ready2L r (l.leaf p) s →
      Layer.target s = lanes root →
      rd (semXIR (crTape c π L) (walk2L l r.base r.slot shift d) s).M crOk = 0) ∨
    ∃ t : Digest, prefixWalk2L l (L.take r.cutoff) p root shift d = some t ∧
      ∀ s : St, Ready2L r (l.leaf p) s → Layer.target s = lanes root →
        let u := semXIR (crTape c π L) (walk2L l r.base r.slot shift d) s
        Ready2L r (l.leaf p) u ∧ Layer.target u = lanes t := by
  induction d generalizing shift with
  | zero =>
    right
    exact ⟨root, by rw [prefixWalk2L], fun s h ht => by rw [walk2L]; exact ⟨h, ht⟩⟩
  | succ d ih =>
    let I := crTape c π L
    let i := l.leaf p / 2^(shift + 1)
    have hdep := leaf_depth2L l p hp
    have hd : (l.leaf p).log2 < 64 := by rw [hdep]; split_ifs <;> cases l <;> decide
    have hr := l.leaf_range p hp
    have big : 0 < l.leaf p := lt_of_lt_of_le (by cases l <;> decide) hr.1
    have size := (Nat.log2_eq_iff big.ne').mp rfl
    have div : 2^d ≤ i ∧ i < 2^(d + 1) := by
      unfold i
      rw [Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity),
        ← pow_add, ← pow_add, show d + (shift + 1) = (l.leaf p).log2 by omega,
        show d + 1 + (shift + 1) = (l.leaf p).log2 + 1 by omega]
      exact size
    have hi : 0 < i := lt_of_lt_of_le (by positivity) div.1
    have di : i.log2 = d := (Nat.log2_eq_iff hi.ne').mpr div
    have inner : i < l.sites := by
      unfold i; rw [pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_le_self (l.leaf p) (2^shift)
      omega
    let a := walk2L l r.base r.slot (shift + 1) d
    let b := fetch2L l (shift + 1) (trialTag2L l (2^d)) 0 r.base r.slot
    have wa := (walk2L_static l r.base r.slot (shift + 1) d 0).1
    have wb := (fetch2L_static l (shift + 1) (trialTag2L l (2^d)) 0 r.base r.slot 0).1
    have keep (s : St) (hs : Inv s.M) :
        rd (semXIR I (walk2L l r.base r.slot shift (d + 1)) s).M crOk =
        rd (semXIR I b (semXIR I a s)).M crOk := by
      rw [walk2L, semXIR_seq, semXIR_seq]
      exact frame I (Layer.half shift) _ (Layer.half_static shift 0).1
        (inv_sem I wb (inv_sem I wa hs)) crOk (by decide)
        ((Layer.half_static shift 0).2.2.2.2.2.2 crOk (by simp))
    rcases ih (shift + 1) (by omega) with ⟨lost, dead⟩ | ⟨t, prev, hit⟩
    · left
      refine ⟨by simp [prefixWalk2L, lost], fun s h ht => ?_⟩
      rw [keep s h.inv]
      exact fetch2L_zero l I _ (inv_sem I wa h.inv) (dead s h ht) _ _ _ _ _
    have htag : trialTag2L l (2^d) = trialTag2L l i := by
      rw [← di]; exact node_tag_pow2L l hi inner
    rcases fetch2L_split l r p (shift + 1) i hp (by omega) rfl t _ htag 0
        (by rw [ite_eq_left inner]) with ⟨missing, dead⟩ | ⟨k, hk, key, len, found⟩
    · left
      refine ⟨by simp [prefixWalk2L, prev, i, missing], fun s h ht => ?_⟩
      rw [keep s h.inv]
      exact dead _ (hit s h ht).1 (hit s h ht).2
    right
    refine ⟨if l.leaf p / 2^shift % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32,
      by simp [prefixWalk2L, prev, i, key], fun s h ht => ?_⟩
    obtain ⟨ready, hx, _⟩ := found _ (hit s h ht).1 (hit s h ht).2
    rw [ite_eq_left inner] at len
    have lim : l.sites ≤ 33554432 := by cases l <;> decide
    dsimp only
    rw [walk2L, semXIR_seq, semXIR_seq]
    exact ⟨ready.half_frame I shift,
      half_raw2L r _ _ shift k ready (by omega) (by omega) hk hx (by omega)⟩

theorem path2L_split (l : Layer2L) (r : Reader2L c π L) (p : Nat) (hp : p < l.sites)
    (root : Digest) :
    (prefixRow2L l (L.take r.cutoff) root p = none ∧ ∀ s : St, Ready2L r (l.leaf p) s →
      Layer.target s = lanes root →
      rd (semXIR (crTape c π L) (path2L l r.base r.slot (l.leaf p).log2) s).M crOk = 0) ∨
    ∃ row, prefixRow2L l (L.take r.cutoff) root p = some row ∧ Reads2L l r root p row := by
  let I := crTape c π L
  have wf := (walk2L_static l r.base r.slot 0 (l.leaf p).log2 0).1
  rcases walk2L_split l r p hp root 0 (l.leaf p).log2 (Nat.zero_add _) with ⟨lost, dead⟩ | ⟨t, prev, hit⟩
  · left
    refine ⟨by simp [prefixRow2L, lost], fun s h ht => ?_⟩
    rw [path2L, semXIR_seq]
    exact fetch2L_zero l I _ (inv_sem I wf h.inv) (dead s h ht) _ _ _ _ _
  rcases fetch2L_split l r p 0 (l.leaf p) hp (by decide) (by simp) t _ (leaf_tag2L l p hp) (sortLeaf2L l)
      (by rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)]) with ⟨missing, dead⟩ | ⟨k, hk, key, len, found⟩
  · left
    refine ⟨by simp [prefixRow2L, prev, missing], fun s h ht => ?_⟩
    rw [path2L, semXIR_seq]
    exact dead _ (hit s h ht).1 (hit s h ht).2
  rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)] at len
  let q := L[k].1.extract 0 l.payloadSize
  have hq : q.size = l.payloadSize := by unfold q; rw [ByteArray.size_extract]; omega
  obtain ⟨ok, eq⟩ := l.expand_valid hq
  have split : q ++ L[k].1.extract l.payloadSize L[k].1.size = L[k].1 := by
    unfold q
    rw [Lvm6.Inner4Ary.Node.extract_append_extract _ (Nat.zero_le _) (by omega) le_rfl,
      Lvm6.CompactB.ByteArray.extract_self]
  refine .inr ⟨l.expandPayload q, by simp [prefixRow2L, prev, key, q], hp, ok, ?_⟩
  intro s h ht
  obtain ⟨hu, hx, hn⟩ := found _ (hit s h ht).1 (hit s h ht).2
  dsimp only
  rw [path2L, semXIR_seq]
  exact ⟨hu, k, hk, _, by rw [eq]; exact split.symm, hx, hn⟩

/-! ### 2. `batch_decode2L`: connecting `batch2L_sem` + `columns2L_sem` to `DecodedAt2L` -/

noncomputable section

def values2L {ι : Type} (rows : ι → ByteArray) (i : ι) (lane : Fin 32) : E2 :=
  (readE (rows i) (16 * lane.val)).toE2

def agree2L {ι : Type} [Fintype ι] (dom : ι → E2) (T : Tup E2 5) (vals : ι → Fin 32 → E2) : Finset ι :=
  univ.filter fun i => ∀ j : Fin 32, (lanesPoly2L T j.val).eval (dom i) = vals i j

theorem row_word_proj (row : ByteArray) (k : Nat) (hk : k < 64) :
    wK (Layer.little row (8 * k) 8).toUInt64.toBitVec =
      projK2L k (readE row (16 * (k / 2))).toE2 := by
  unfold projK2L readE
  by_cases hmod : k % 2 = 0
  · rw [ite_eq_left hmod, show 8 * k = 16 * (k / 2) by omega]; rfl
  · rw [ite_eq_right hmod, show 8 * k = 16 * (k / 2) + 8 by omega]; rfl

theorem batch_decode2L {k : Fin 2} {r : Reader2L c π L} {root : Digest}
    {pos : Fin (quota2L k) → Nat} {rows : Fin (quota2L k) → ByteArray} {M : Mem}
    (h : BatchInput2L k r root pos rows M)
    (s : St) (hs : Inv s.M) (hm : s.M = M)
    (dom : Fin (quota2L k) ↪ K) (hx : ∀ i, dom i = rdK M (Rows.coords + i.val))
    (T : Tup E2 5) (ht : DegLE (degree2L k) T)
    (miss : (univ \ agree2L (fun i => algebraMap K E2 (dom i)) T (values2L rows)).card ≤ rounds2L k) :
    let t := semXIR (crTape c π L) (.seq (batch2L k r.base r.slot) (columns2L k)) s
    Inv t.M ∧ Layer.Retains s.M t.M ∧ DecodedAt2L k T t.M := by
  let I := crTape c π L
  let v := semXIR I (batch2L k r.base r.slot) s
  have b := batch2L_sem h s hs hm
  have hcoords (i : Fin (quota2L k)) : dom i = rdK v.M (Rows.coords + i.val) := by
    refine (hx i).trans (congrArg wK (b.outside _ ?_ (.inl ?_)).symm)
    · exact le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    · have hq := (quota2L_bound k).1
      have hh : Rows.coords + 65554 ≤ sampleBase2L := by decide
      omega
  have hz : XB.mem6B ≤ v.M.size := h.mem.trans_eq b.size.symm
  have hIn : Inputs2L k v.M (fun a => Solver.component (projK2L a) (lanesPoly2L T (a / 2))) := by
    refine ⟨dom, hcoords, fun a ha => ⟨(Solver.component_deg _ _).trans (ht _), ?_⟩⟩
    have hsub : (univ.filter fun i : Fin (quota2L k) =>
        (Solver.component (projK2L a) (lanesPoly2L T (a / 2))).eval (dom i) ≠ sample2L k v.M a i.val) ⊆
        univ \ agree2L (fun i => algebraMap K E2 (dom i)) T (values2L rows) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, agree2L, not_forall] at hi ⊢
      refine ⟨⟨a / 2, by unfold width2L at ha; omega⟩, ?_⟩
      intro heq
      apply hi
      have hEval := Solver.component_eval (algebraMap K E2) (projK2L a) (projK2L_linear a)
        (lanesPoly2L T (a / 2)) (dom i)
      rw [hEval, heq]
      dsimp only [sample2L, rdK, values2L]
      rw [b.data i i.isLt a ha]
      exact (row_word_proj (rows i) a ha).symm
    exact (card_le_card hsub).trans miss
  obtain ⟨hv, hrec, hkeep⟩ := columns2L_sem k I v b.inv hz _ hIn
  rw [semXIR_seq]
  refine ⟨hv, ?_, ?_⟩
  · intro z hz'
    have sm : sampleStop2L k ≤ XB.mem6B := by fin_cases k <;> decide
    have hi : destination2L k (width2L k) ≤ XB.mem6B := by fin_cases k <;> decide
    have lo : sampleBase2L ≤ Decoder.bank false := by decide
    obtain ⟨reg, _, addr⟩ := hz'
    have h202 : 202 < regs := by decide
    have hpres : Preserved2L k (width2L k) z := by
      unfold Preserved2L
      refine ⟨by omega, ?_⟩
      rcases addr with hlt | hge
      · left; exact lt_of_lt_of_le hlt lo
      · right; right; right; exact hi.trans hge
    exact (hkeep z hpres).trans ((b.outside z reg (by
      rcases addr with hlt | hge
      · exact .inl hlt
      · exact .inr (sm.trans hge))).trans (congrArg (fun m => X.rd m z) hm.symm))
  · intro a ha j hj
    exact (hrec a ha ha j hj).trans (Solver.component_coeff (projK2L a) (lanesPoly2L T (a / 2)) j)

end
end Packed674.S2.Path2L

/-! ### 3. 2-layer `TrialMatches2L` and `TrialMatches2L.decode` -/

namespace Packed674.S2.Layer2L
open RecursionFast Lvm6.Balanced Packed674.S2.JointScan2L

def point2L (l : Layer2L) (j : Nat) : OProg Nat :=
  OProg.query (DomainLog.request l.idx (j / 4)) fun d =>
    .ret (Packed674.Layer.little ⟨d.toArray⟩ (8 * (j % 4)) 8)

end Packed674.S2.Layer2L

namespace Packed674.S2.Pipeline2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.RowFold2L Packed674.S2.Path2L
open Packed674.S2.Decoder2L Packed674.S2.Install2L Packed674.S2.Input2L
open Lvm6.Balanced.Rows (cursor)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 2} {r : Reader2L c π L} {root : Digest}

def readable2L (k : Fin 2) (r : Reader2L c π L) (root : Digest)
    (j : Fin (JointPrice2L.points k)) : Prop :=
  (prefixRow2L (Replay2L.tree2L k) (L.take r.cutoff) root j.val).isSome = true

def rawRow2L (k : Fin 2) (r : Reader2L c π L) (root : Digest)
    (j : Fin (JointPrice2L.points k)) : ByteArray :=
  (prefixRow2L (Replay2L.tree2L k) (L.take r.cutoff) root j.val).getD .empty

def present2L (k : Fin 2) (r : Reader2L c π L) (root : Digest) (M : Mem)
    (j : Fin (JointPrice2L.points k)) : Bool :=
  (JointScan2L.point M k.val j.val).isSome && decide (readable2L k r root j)

theorem raw_reads2L (j : Fin (JointPrice2L.points k)) (h : readable2L k r root j) :
    Reads2L (Replay2L.tree2L k) r root j.val (rawRow2L k r root j) := by
  have range : j.val < (Replay2L.tree2L k).sites := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  rcases path2L_split (Replay2L.tree2L k) r j.val range root with ⟨dead, _⟩ | ⟨row, hit, op⟩
  · simp [readable2L, dead] at h
  · simpa only [rawRow2L, hit, Option.getD_some] using op

theorem coverage2L {M : Mem} {x : Fin (JointPrice2L.points k) → Word} (st : Staged2L k r root M)
    (point : ∀ j : Fin (JointPrice2L.points k), ∀ z, JointScan2L.point M k.val j.val = some z → z = (x j).toNat) :
    Coverage2L k r root M (present2L k r root M) x (rawRow2L k r root) := by
  constructor
  · exact st
  · intro j h
    obtain ⟨somePoint, read⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp somePoint
    exact ⟨hz.trans (congrArg some (point j z hz)), raw_reads2L j (of_decide_eq_true read)⟩
  · intro j h
    by_cases hp : (JointScan2L.point M k.val j.val).isSome
    · right
      have range : j.val < (Replay2L.tree2L k).sites := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
      rcases path2L_split (Replay2L.tree2L k) r j.val range root with ⟨_, fail⟩ | ⟨row, hit, _⟩
      · intro s hs out hj
        have stage := st.outside out
        let I := crTape c π L
        let l := Replay2L.tree2L k
        have prime := prime2L_sem I s hs stage j.val hj
        obtain ⟨ready, digest, _, hb⟩ := prepared2L l r root j.val _ prime range
        have hdep := leaf_depth2L l j.val range
        rw [locate2L, leafRoute2L, semXIR_seq, semXIR_seq, semXIR_ite, show Replay2L.tree2L k = l from rfl, hb, ← stage.base, ← stage.slot]
        by_cases hpd : j.val < l.deep
        · rw [ite_eq_left hpd, ite_eq_right (by decide : (1 : Word) ≠ 0)]
          rw [ite_eq_left hpd] at hdep; rw [← hdep]; exact fail _ ready digest
        · rw [ite_eq_right hpd, ite_eq_left rfl]
          rw [ite_eq_right hpd] at hdep; rw [← hdep]; exact fail _ ready digest
      · simp [present2L, hp, readable2L, hit] at h
    · exact .inl (Option.not_isSome_iff_eq_none.mp hp)

def sites2L (k : Fin 2) (pre : Log) (root : Digest) (x : Fin (JointPrice2L.points k) → Word)
    (cs : Array (FE2 × FE2)) (P : E2[X]) : Finset (Fin (JointPrice2L.points k)) :=
  univ.filter fun j => ∃ row, prefixRow2L (Replay2L.tree2L k) pre root j.val = some row ∧
    result2L (x j) cs row = P.eval (algebraMap K E2 (wK (x j)))

theorem sites2L_hit {x : Fin (JointPrice2L.points k) → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}
    {j : Fin (JointPrice2L.points k)} (mem : j ∈ sites2L k (L.take r.cutoff) root x cs P) :
    readable2L k r root j ∧
      result2L (x j) cs (rawRow2L k r root j) = P.eval (algebraMap K E2 (wK (x j))) := by
  obtain ⟨row, hit, eq⟩ := (mem_filter.mp mem).2
  simp [readable2L, rawRow2L, hit, eq]

theorem sites2L_hidden {x : Fin (JointPrice2L.points k) → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}
    (M : Mem) :
    let S := sites2L k (L.take r.cutoff) root x cs P
    S \ S.filter (fun j => present2L k r root M j = true) =
      S.filter (fun j => JointScan2L.point M k.val j.val = none) := by
  dsimp only
  ext j
  by_cases m : j ∈ sites2L k (L.take r.cutoff) root x cs P
  · simp [present2L, m, (sites2L_hit (r := r) m).1]
  · simp [m]

def Points2L (k : Fin 2) (L : Log) (M : Mem) : Prop :=
  ∀ j : Fin (JointPrice2L.points k), JointScan2L.point M k.val j.val = ((Replay2L.tree2L k).point2L j.val).runLog L

def decodeLayer2L (k : Fin 2) : XIR := XIR.seq (load2L probe2L restore2L k) (columns2L k)

structure TrialMatches2L (k : Fin 2) (L pre : Log) (root : Digest)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (T : Tup E2 5) (x : Fin (JointPrice2L.points k) → Word) : Prop where
  degree : DegLE (degree2L k) T
  points : ∀ j : Fin (JointPrice2L.points k), ∀ z, ((Replay2L.tree2L k).point2L j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 19 x
  visible : ∃ loss : Nat, quota2L k + 18 + loss ≤ (sites2L k pre root x cs P).card ∧
    ((sites2L k pre root x cs P).filter fun j => ((Replay2L.tree2L k).point2L j.val).runLog L = none).card ≤ loss
  errors : ∀ (pos : Fin (quota2L k) → Fin (JointPrice2L.points k)) (dom : Fin (quota2L k) ↪ K),
    (∀ i, pos i ∈ sites2L k pre root x cs P) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree2L (fun i => algebraMap K E2 (dom i)) T
      (values2L fun i => (prefixRow2L (Replay2L.tree2L k) pre root (pos i).val).getD .empty)).card ≤ rounds2L k

theorem TrialMatches2L.decode {cs : Array (FE2 × FE2)} {P : E2[X]} {T : Tup E2 5}
    {x : Fin (JointPrice2L.points k) → Word}
    (h : TrialMatches2L k L (L.take r.cutoff) root cs P T x)
    (s : St) (hs : X.Inv s.M) (st : Staged2L k r root s.M) (pts : Points2L k L s.M)
    (tb : Tables2L k cs P s.M) :
    let t := semXIR (crTape c π L) (decodeLayer2L k) s
    X.Inv t.M ∧ Layer.Retains s.M t.M ∧ DecodedAt2L k T t.M := by
  obtain ⟨loss, enough, hidden⟩ := h.visible
  let S := sites2L k (L.take r.cutoff) root x cs P
  let ok := accepts2L (present2L k r root s.M) x (rawRow2L k r root) cs P
  have cov := coverage2L (x := x) st fun j z eq => h.points j z ((pts j).symm.trans eq)
  have miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ loss := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_))
      (show (S \ S.filter (fun j => present2L k r root s.M j = true)).card ≤ _ from ?_)
    · intro j hj
      obtain ⟨mem, vis⟩ := mem_filter.mp hj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨vis, decide_eq_true (sites2L_hit (r := r) mem).2⟩⟩)
    · unfold S
      rw [sites2L_hidden]
      have eq : ∀ j : Fin (JointPrice2L.points k), JointScan2L.point s.M k.val j.val =
          ((Replay2L.tree2L k).point2L j.val).runLog L := pts
      simp_rw [eq]
      exact hidden
  have reads : ∀ i, ok i = true → Reads2L (Replay2L.tree2L k) r root i.val (rawRow2L k r root i) :=
    fun i hi => (cov.hit i (Bool.and_eq_true_iff.mp hi).1).2
  let I := crTape c π L
  let v := semXIR I (.seq (TrialRows2L.collect2L k (probe2L k)) (restore2L k)) s
  obtain ⟨hv, f, pos, dom, hp, input⟩ := select_batch2L k r root s hs st x ok (rawRow2L k r root)
    _ (probe2L_static k 0).1 (probe2L_ok cov tb) h.distinct S loss miss enough reads
  have sel (i) : pos i ∈ S := by
    have facts := Bool.and_eq_true_iff.mp (hp i).1
    have read := of_decide_eq_true (Bool.and_eq_true_iff.mp facts.1).2
    unfold readable2L at read
    obtain ⟨row, hr⟩ := Option.isSome_iff_exists.mp read
    have eq := of_decide_eq_true facts.2
    rw [rawRow2L, hr, Option.getD_some] at eq
    exact mem_filter.mpr ⟨mem_univ _, row, hr, eq⟩
  have err := h.errors pos dom sel (fun i => (hp i).2.2)
  obtain ⟨hi, g, hvals⟩ := batch_decode2L input v hv rfl dom (fun j => (hp j).2.1) T h.degree err
  simp only [v, I, semXIR_seq, st.base, st.slot] at hi g hvals
  simp only [decodeLayer2L, load2L, semXIR_seq]
  exact ⟨hi, fun z hz => (g z hz).trans (f z hz), hvals⟩

end
end Packed674.S2.Pipeline2L

/-! ### 4. `JointScan2L` frame & 2-layer `Cascade2L` (`Carry2L`, `Start2L`, `scan_layer2L`) -/

namespace Packed674.S2.JointScan2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.CombinedCert
open Lvm6.Balanced.Adaptive.DensePruning
open Packed674 Packed674.S2 Packed674.S2.Replay2L
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000

def AwayFrom2L (l z : Nat) : Prop := regs ≤ z ∧ (z < base l ∨ base l + 2^26 ≤ z)

theorem deposit_frame2L (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 2) (free : AwayFrom2L l z) :
    rd (semXIR I (deposit l) s).M z = rd s.M z := by
  obtain ⟨high, away⟩ := free
  unfold regs at high
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord, a]
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF, inRange, Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange, Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange, kcEval, kcStep, upd, hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange, kcEval, kcStep, upd, XOp.eval, BitVec.lt_def, toNat_toWord
      (show groups l < 2^64 by omega), a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit, branch]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h, semXIR_seq, branch, hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 z (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h', ite_true, show (1 : Word) ≠ 0 by decide, ite_false]
      have lim := groups_le l
      rw [hw, ite_eq_right (by unfold slot; omega)]
      exact hf z (by omega)
    · simp only [h', ite_false, ite_true]
      exact hf z (by omega)
  · rw [ite_eq_right h]; rfl

theorem step_frame2L (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 2) (free : AwayFrom2L l z) :
    rd (semXIR I (step l) s).M z = rd s.M z := by
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  rw [step, semXIR_seq, hframe I _ _ (skip_static 5).2.1 z free.1, visit, semXIR_seq,
    deposit_frame2L I v hv hz' hl free, hframe I _ s (readGroup_static l).2.1 z free.1]

theorem iter_frame2L (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 2) (free : AwayFrom2L l z) (n : Nat) :
    rd (iterL (semXIR I (step l)) 207 n s).M z = rd s.M z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    have h := free.1
    rw [iterL_succ', rd_decS (by unfold regs at h; omega), step_frame2L I t hi hsize hl free]
    exact ih

theorem scan_frame2L (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 2) (free : AwayFrom2L l z) :
    rd (semXIR I (scan l) s).M z = rd s.M z := by
  obtain ⟨hw, hsize, _, hslot⟩ :=
    Packed674.S2.JointScan2L.init_loop I s start start_static.1 start_static.2.1 hs hz z free.1
  rw [scan, Packed674.S2.JointScan2L.run_loop I s start (step l) _ rfl]
  exact (iter_frame2L I _ hw hsize hl free _).trans hslot

theorem scan_exact2L {c : Digest} {π : Proof} {L : Log} {k : Fin 2}
    (r : Path2L.Reader2L c π L) (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clear : ∀ g < groups k.val, rd s.M (slot k.val g + 4) = 0)
    (j : Fin (JointPrice2L.points k)) :
    point (semXIR (extractorInput c π L).toArray (scan k.val) s).M k.val j.val =
      ((Replay2L.tree2L k).point2L j.val).runLog L := by
  have hi : (Replay2L.tree2L k).idx = k.val := Replay2L.tree2L_idx k
  have hj : j.val < (Replay2L.tree2L k).sites := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  have hg : j.val / 4 < groups k.val := by
    rw [← hi]; have := Layer2L.trial_groups2L (Replay2L.tree2L k); omega
  unfold Layer2L.point2L
  rw [← Layer2L.extract_trial_point2L c π L r.dom.hq r.dom.ht hp hd (Replay2L.tree2L k) j.val hj, hi,
    point_spec c π L r.dom.hq r.dom.ht hp hd k.isLt hg]
  unfold point
  rw [scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by decide : 4 < 5),
    scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by omega : j.val % 4 < 5),
    fold_lookup _ _ _ _ hd, fold_lookup _ _ _ _ hd, clear _ hg]
  cases lookup L k.val (j.val / 4) <;> simp [show j.val % 4 ≠ 4 by omega]

end Packed674.S2.JointScan2L

namespace Packed674.S2.Cascade2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Packed674.Machine Packed674.S2 Packed674.S2.Replay2L Packed674.S2.RowFold2L Packed674.S2.JointScan2L
open Packed674.S2.JointInput2L Packed674.S2.Path2L Packed674.S2.Pipeline2L
open Packed674.S2.Root2L Packed674.S2.Input2L Packed674.S2.Install2L
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader2L c π L} {M N : Mem} {n m : Nat} {k : Fin 2}

def Held2L (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < JointScan2L.base m) ∨
    (headerAddr2L 0 ≤ z ∧ z < headerAddr2L 0 + 8 * n) ∨
    (challenge2L 0 0 ≤ z ∧ z < RowFold.coeffBase)

def Fixed2L (n m : Nat) (M N : Mem) : Prop := ∀ z, Held2L n m z → rd N z = rd M z

def Clear2L (k : Fin 2) (M : Mem) : Prop :=
  ∀ g < groups k.val, rd M (JointScan2L.slot k.val g + 4) = 0

structure Carry2L (n m : Nat) (r : Reader2L c π L) (cs : Fin 2 → Array (FE2 × FE2)) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 2, i.val < n → BeforeRoot2L i r M
  clear : ∀ i : Fin 2, i.val < m → Clear2L i M
  ch : ∀ i : Fin 2, Challenges2L i (cs i) M

theorem Held2L.bounds {z : Nat} (a : Held2L n m z) (hn : n ≤ 2) (hm : m ≤ 2) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Layer.Persistent z := by
  unfold Held2L at a
  unfold Layer.Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      JointScan2L.base 2 ≤ Rows.countAddr ∧ Rows.positions + 65554 ≤ headerAddr2L 0 ∧
      headerAddr2L 0 + 16 ≤ challenge2L 0 0 ∧ challenge2L 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr2L 0 ∧ Rows.countAddr < RowFold.coeffBase ∧
      RowFold.coeffBase ≤ Samples.base ∧ Samples.base < XB.mem6B := by decide
  unfold JointScan2L.base at a b
  omega

theorem Fixed2L.challenges {cs : Array (FE2 × FE2)} (f : Fixed2L n m M N)
    (a : Challenges2L k cs M) : Challenges2L k cs N := by
  refine ⟨a.1, fun j hj => ?_⟩
  have lo : challenge2L 0 0 ≤ challenge2L k j := by unfold challenge2L; simp; omega
  have hi : challenge2L k j + 3 < RowFold.coeffBase := by
    unfold challenge2L RowFold.coeffBase
    have := k.isLt; omega
  have h (z : Nat) (l : challenge2L k j ≤ z) (u : z ≤ challenge2L k j + 3) :=
    f z (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
  exact ⟨(rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).1,
    (rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).2⟩

theorem Carry2L.keep {cs : Fin 2 → Array (FE2 × FE2)} {n' m' : Nat}
    (a : Carry2L n m r cs M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : Fixed2L n' m' M N) : Carry2L n' m' r cs N := by
  have hz : XB.mem6B ≤ N.size := sz.symm ▸ a.mem
  refine ⟨hz, ?_, ?_, fun i => f.challenges (a.ch i)⟩
  · intro l hl
    have p := a.roots l (hl.trans_le hn)
    refine ⟨hz, p.base, p.slot, (f _ (.inl p.slot)).trans p.ptr, ?_, ?_⟩
    · intro i hi
      exact (f _ (.inr (.inl (by rw [p.base]; omega)))).trans (p.index i hi)
    · exact (f _ (.inr (.inr (.inr (.inl (by unfold headerAddr2L; simp; omega)))))).trans p.sep
  · intro l hl g hg
    have hg' := hg.trans_le (groups_le _)
    exact (f _ (.inr (.inr (.inl (by unfold JointScan2L.slot JointScan2L.base; omega))))).trans
      (a.clear l (hl.trans_le hm) g hg)

theorem Carry2L.retain {cs : Fin 2 → Array (FE2 × FE2)}
    (a : Carry2L k.val k.val r cs M) (sz : N.size = M.size)
    (h : Layer.Retains M N) : Carry2L k.val k.val r cs N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2

def InitFrame2L (M N : Mem) : Prop :=
  ∀ z, 2^32 ≤ z → z < 2^32 + 2^27 → rd N z = rd M z

theorem InitFrame2L.points (frame : InitFrame2L M N) (k : Fin 2)
    (j : Fin (JointPrice2L.points k)) :
    JointScan2L.point N k.val j.val = JointScan2L.point M k.val j.val := by
  have b : j.val < 2^25 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan2L.slot k.val (j.val / 4) + i) = rd M (JointScan2L.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold JointScan2L.slot JointScan2L.base <;> omega
  unfold JointScan2L.point
  rw [f 4 le_rfl, f (j.val % 4) (by omega)]

def OutputFrame2L (M N : Mem) : Prop :=
  ∀ z, Decoder.outputBase ≤ z → z < 2^33 + 2^30 → rd N z = rd M z

theorem OutputFrame2L.decoded {T : Tup E2 5} (f : OutputFrame2L M N) (k : Fin 2)
    (h : DecodedAt2L k T M) : DecodedAt2L k T N := by
  intro a ha j hj
  have lo : Decoder.outputBase ≤ destination2L k a + j :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hi : destination2L k a + j < 2^33 + 2^30 := by
    have hstep := dest2L_mono k (show a + 1 ≤ 64 by omega)
    rw [dest2L_step] at hstep
    have htop : destination2L k 64 ≤ 2^33 + 2^30 := by fin_cases k <;> decide
    omega
  exact (congrArg wK (f _ lo hi)).trans (h a ha j hj)

structure Start2L (k : Fin 2) (r : Reader2L c π L) (cs : Fin 2 → Array (FE2 × FE2)) (M : Mem) : Prop where
  carry : Carry2L (k.val + 1) k.val r cs M
  points : Points2L k L M

theorem scan_layer2L {cs : Fin 2 → Array (FE2 × FE2)} (k : Fin 2) (s : St) (inv : X.Inv s.M)
    (hp : π.size < 2^64) (a : Carry2L (k.val + 1) (k.val + 1) r cs s.M) :
    let t := semXIR (crTape c π L) (JointScan2L.scan k.val) s
    X.Inv t.M ∧ Start2L k r cs t.M ∧ OutputFrame2L s.M t.M := by
  have f := fun z (h : AwayFrom2L k.val z) => scan_frame2L (crTape c π L) s inv a.mem k.isLt h
  have b : JointScan2L.base k.val + 2^26 ≤ headerAddr2L 0 ∧
      headerAddr2L 0 ≤ challenge2L 0 0 ∧ headerAddr2L 0 ≤ XB.mem6B ∧
      pLSlot < JointScan2L.base k.val ∧ headerAddr2L 0 ≤ Decoder.outputBase ∧
      regs ≤ Decoder.outputBase := by fin_cases k <;> decide
  refine ⟨inv_sem _ (scan_static _).1 inv, ⟨a.keep le_rfl (by omega) (size_sem ..) ?_,
    scan_exact2L r hp r.unique s inv a.mem (a.clear k (by omega))⟩, ?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt k.isLt.le).1
    unfold Held2L at hz
    exact f z ⟨hr, by omega⟩
  · intro z hz _
    exact f z ⟨by omega, .inr (by omega)⟩

end Packed674.S2.Cascade2L
