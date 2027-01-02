import PublicRound76
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span piece piece_empty draws bridge)
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
def extra (l : Layer) := if l == .last then 1 else 2
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
theorem expand_route (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (h : (morePositions l n a ps).runLog L = some (out,d)) (o : Nat) :
    Route L v (List.replicate n (o,0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [morePositions,OProg.runLog] at h
    rw [h.2]; exact Route.empty
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route.blank o hb).append (ih b _ hr)
theorem draw_positions {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (trialDraw l a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 (if l == .last then 1 else 2)) a d := by
  unfold trialDraw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact Route.cons hb (expand_route l _ _ _ he _)
    · cases hr
  · cases h
theorem on_disk (h : View π front v) (a n : Nat) (lo : 4016 ≤ a) (hi : a+n ≤ 13384) :
    piece v (a+672,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+672+n = a+n+672 by omega,h.disk _ _ lo (by omega) hi]
theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 4016 ≤ o) (hi : o+200 ≤ 13384)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (trialSeed l) u initial t) :
    Route L v (draws (o+672) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Packed674.Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+672,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Packed674.Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩
theorem counters {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {n : Nat} {out : Array Packed674.Sample}
    (early : (l == .last) = false)
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) t) :
    t.pi = c.pi ∧ t.k = c.k+8+queries l*rowBytes l ∧
    t.pending = c.pi.extract (c.k+8) t.k ∧
    ∃ d ps, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (trialDraw l d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) := by
  obtain ⟨d,mem,run⟩ := auth
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨st,file,_⟩ := rows_state opened
  obtain ⟨_,pos,pend⟩ := _root_.Trial.Entry.Opening.Trace.Route.rows_buffer opened (Nat.le_refl _) (by simp [early])
  rw [len] at pos
  simp only [early,Bool.false_eq_true,↓reduceIte] at pend
  exact ⟨file,pos,pend,d,ps,mem,by rw [st]; exact draw⟩
theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 4016 ≤ o) (hi : o+208+queries l*rowBytes l+8 ≤ 13384)
    (early : (l == .last) = false)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) r)
    (grouped : Success L (Packed674.Wire.group price) r mix t) :
    Route L v ([(o+672+104,96)] ++ draws (o+672+200) 8 (extra l) ++
      [(o+672+208,queries l*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+672+104,96)] ++ draws (o+672+200) 8 (extra l)) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+queries l*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨pr,kr,br,d,ps,mem,draw⟩ := counters early auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+672+104,96)] c.st d := by
    apply Route.one
    rw [show o+672+104 = o+104+672 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+672+200) 8 (extra l)) d r.st := by
    apply draw_positions (ps := ps)
    rw [show o+672+200 = o+200+672 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+672+208,queries l*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+672+208 = o+208+672 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,pr,file,kr,pos] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(queries l*rowBytes l+8) = o+200+8+queries l*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩
end Packed674.Columns14.PublicChain
