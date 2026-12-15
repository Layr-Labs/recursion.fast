-- R15 H19 port of CryptoOps #140 G3R24Read.
import R15Schedule
import Lvm6CertRead
import Lvm6XLeft

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.Cert

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Q (PE6 EK6 contrib6 bodyTo decode6)
open Lvm6.X (piece6 pieces6 readTrace6 leftOf6 sigOf)
open Lvm6.Node.R14 (P6T24 streamIdx24 recOff24 P17T24)

def entOkAt (leafLs : List ℕ) (e : PE6) : Bool :=
  e.len % 8 == 0 && match e.k with
  | .fs _ _ => !(e.len == 64) && !(decide (e.len ∈ leafLs))
  | .leaf => decide (e.len ∈ leafLs) && !(e.len == 64)
  | .node .. => e.len == 64
  | _ => false

theorem contrib6_eq_piece6At (leafLs : List ℕ) {tr : Trace} {i : ℕ} {p : PE6} {e : ByteArray × Digest} (hp : entOkAt leafLs p = true)
    (he : tr.getD i dflt = e) (hs : e.1.data.toList.length = p.len) :
    contrib6 tr i p = piece6 leafLs (aOf tr (i - 1)) e := by
  have hq : bl (qOf tr i) = e.1.data.toList := by rw [qOf, he]; rfl
  obtain ⟨k, len⟩ := p
  simp only at hs
  subst hs
  cases k with
  | q0 => simp [entOkAt] at hp
  | seed => simp [entOkAt] at hp
  | fs st g =>
    simp [entOkAt] at hp
    simp [contrib6, piece6, hq, hp]
  | leaf =>
    simp [entOkAt] at hp
    simp [contrib6, piece6, hq, hp]
  | node pd sh h lvl cap =>
    simp [entOkAt] at hp
    simp [contrib6, piece6, hq, hp]

/-- The entries along a walk: the plan's contributions are the classifier's pieces. -/
theorem bodyTo_walkAt (leafLs : List ℕ) (W : ℕ → Word) (tr : Trace) :
    ∀ (Q : List PE6) (u k : ℕ) (prev : Digest), (∀ p ∈ Q, entOkAt leafLs p = true) →
    (∀ j, tr.getD (k + 1 + j) dflt =
      ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2).getD j dflt) →
    aOf tr k = prev →
    (List.range Q.length).flatMap (fun j => contrib6 tr (k + 1 + j) (Q.getD j default)) =
      pieces6 leafLs prev ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
  | [], _, _, _, _, _, _ => rfl
  | p :: Q, u, k, prev, hQ, htr, hprev => by
    have hp := hQ p (by simp)
    have h8 : p.len % 8 = 0 := by
      simp only [entOkAt, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    have h0 := htr 0
    simp only [List.map_cons, Lvm.X.walk, List.getD_cons_zero, Nat.add_zero] at h0
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.map_cons, Lvm.X.walk, pieces6]
    congr 1
    · rw [List.getD_cons_zero, Nat.add_zero, contrib6_eq_piece6At leafLs hp h0 (size_entAt W u h8),
        show k + 1 - 1 = k by omega, hprev]
    · have ih := bodyTo_walkAt leafLs W tr Q (u + 5 + p.len / 8) (k + 1) (Lvm.X.entAt W u p.len).2
        (fun p' hp' => hQ p' (by simp [hp'])) (fun j => by
          have := htr (j + 1)
          simp only [List.map_cons, Lvm.X.walk, List.getD_cons_succ] at this
          rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]
          exact this)
        (by rw [aOf, h0])
      rw [← ih]
      congr 1
      funext j
      simp only [List.getD_cons_succ, Nat.succ_eq_add_one]
      rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega]

theorem reassemble6_walkAt (leafLs : List ℕ) (W : ℕ → Word) {p0 p1 : PE6} {Q : List PE6} (h0 : p0.k = .q0) {st g : ℕ}
    (h1 : p1.k = .fs st g) (hQ : ∀ p ∈ Q, entOkAt leafLs p = true) (e0 e1 : ByteArray × Digest) (u : ℕ) :
    Lvm6.Q.reassemble6 (p0 :: p1 :: Q)
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) =
      Lvm6.X.reassemble6 leafLs
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) := by
  have hb := bodyTo_walkAt leafLs W (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
    Q u 1 e1.2 hQ (fun j => by rw [show 1 + 1 + j = j + 1 + 1 by omega]; rfl) rfl
  have c0 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 0 p0 = [] := by
    simp only [contrib6, h0]
  have c1 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 1 p1 =
      e1.1.data.toList.drop 32 := by
    simp only [contrib6, h1]
    rfl
  rw [Lvm6.Q.reassemble6, bodyTo_cons2, c0, c1, hb]
  rfl

abbrev leafLs24 : List ℕ := [224, 256]

def lens24 : List ℕ := (P6T24.drop 1).map PE6.len

def words24 (q : Stack) (u : ℕ) : Word := Lvm6.X.stW q (recOff24 + u)

theorem streamWord24_eq (q : Stack) (u : ℕ) :
    (FK.ofBF64 (q (streamIdx24 u))).val.toBitVec = words24 q u := by
  unfold words24 Lvm6.X.stW streamIdx24
  rw [Nat.add_comm u]
  rfl

theorem planSeed24 : P6T24 = ⟨.q0, 7⟩ :: ⟨.fs 0 0, seedLen P17T24⟩ :: P6T24.drop 2 := rfl

theorem planLeafLengths24 : P17T24.levs.map V.Lev.lb = [224, 256, 256, 256] := by
  decide +kernel

/-- Validate the stream geometry and its serialization in the same kernel reduction. -/
theorem streamChecks24 :
    (P6T24.drop 2).all (entOkAt leafLs24) = true ∧
    lens24.all (fun n ↦ decide (n % 8 = 0 ∧ n < 2 ^ 32)) = true ∧
    6 + Lvm.X.lanesOf lens24 ≤ 2 ^ 17 ∧
    (lens24.length < 2 ^ 32 ∧ Lvm.X.segLen false (Lvm6.X.pSeg6 leafLs24 lens24) < 2 ^ 32) := by
  decide +kernel

theorem laneLimit24 : 6 + Lvm.X.lanesOf lens24 ≤ 2 ^ 17 := streamChecks24.2.2.1

theorem planEntries24 : (P6T24.drop 2).all (entOkAt leafLs24) = true := by
  exact streamChecks24.1

theorem lens24_seed : lens24 = seedLen P17T24 :: (P6T24.drop 2).map PE6.len := rfl

theorem reassembleT24 (W : ℕ → Word) :
    Lvm6.Q.reassemble6 P6T24 (readTrace6 lens24 W) =
      Lvm6.X.reassemble6 leafLs24 (readTrace6 lens24 W) := by
  rw [readTrace6, lens24_seed]
  nth_rw 1 [planSeed24]
  exact reassemble6_walkAt leafLs24 W rfl rfl (List.all_eq_true.mp planEntries24) (Lvm.X.q0Ent W)
    (Lvm.X.entAt W 6 (seedLen P17T24)) (6 + 5 + seedLen P17T24 / 8)

theorem lens24_aligned : ∀ n ∈ lens24, n % 8 = 0 := by
  exact fun n hn => (of_decide_eq_true (List.all_eq_true.mp streamChecks24.2.1 n hn)).1

theorem lens24_fits : 6 + (lens24.map fun n ↦ 5 + n / 8).sum ≤ nL := by
  have convert (l : List ℕ) (h : 6 + Lvm.X.lanesOf l ≤ 2 ^ 18) :
      6 + (l.map fun n ↦ 5 + n / 8).sum ≤ nL := h
  exact convert lens24 (laneLimit24.trans (by decide))

theorem decode24_eq (W : ℕ → Word) :
    decode6 P6T24 ((List.range nL).map W) = readTrace6 lens24 W := by
  have hl : P6T24.map PE6.len = 7 :: lens24 := by
    rw [lens24_seed]
    exact (congrArg (List.map PE6.len) planSeed24).trans (by
      rw [List.map_cons, List.map_cons])
  rw [decode6, hl]
  have ha := lens24_aligned
  have hf := lens24_fits
  generalize lens24 = lengths at ha hf ⊢
  change entryAt (wordsBytes ((List.range nL).map W)) 1 7 ::
      readEntries (wordsBytes ((List.range nL).map W)) (8 * 6) lengths = _
  rw [entryAt_q0 W, readEntries_walk W lengths 6 ha hf]
  rfl

def trace24 (q : Stack) : Trace := decode6 P6T24 ((List.range nL).map (words24 q))

theorem trace24_eq (q : Stack) : trace24 q = readTrace6 lens24 (words24 q) :=
  decode24_eq _

def sigWord24 (q : Stack) (o t : ℕ) : FK := FK.ofBF64 (q (streamIdx24 (QD.sB + o + t)))

def childSig24 (q : Stack) : Sig := sigAt' (sigWord24 q 0) 0

def leafSig24 (q : Stack) : Sig := sigAt' (sigWord24 q 597) 0

theorem readSig24_eq (q : Stack) (o : ℕ) :
    sigOf (Lvm6.X.stW q) (recOff24 + QD.sB + o) = sigAt' (sigWord24 q o) 0 := by
  refine sigOf_eq_sigAt' fun t _ ↦ ?_
  simp only [sigWord24, Nat.zero_add, streamWord24_eq, words24, Nat.add_assoc]

def signedChild24 (q : Stack) : Signed :=
  ⟨Lvm6.Q.reassemble6 P6T24 (trace24 q), trace24 q, childSig24 q⟩

theorem signedChild24_eq (q : Stack) :
    signedChild24 q = leftOf6 lens24 leafLs24 (Lvm6.X.stW q) recOff24 (recOff24 + QD.sB) := by
  simp only [signedChild24, leftOf6, trace24_eq, reassembleT24, childSig24]
  rw [← readSig24_eq q 0, Nat.add_zero]
  rfl

theorem leafSig24_eq (q : Stack) :
    leafSig24 q = sigOf (Lvm6.X.stW q) (recOff24 + QD.sB + 597) :=
  (readSig24_eq q 597).symm

theorem levelZeroNativeLeafWidth24 :
    8 * min (V.occL P17T24.levs 19 128) 128 = 224 := by
  decide +kernel

end Lvm6.Cert

#print axioms Lvm6.Cert.signedChild24_eq
#print axioms Lvm6.Cert.leafSig24_eq
#print axioms Lvm6.Cert.streamChecks24
#print axioms Lvm6.Cert.levelZeroNativeLeafWidth24
