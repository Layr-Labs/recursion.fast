-- Multiaffinity of the shape-B phases (`MAOKB`, `M = 22`, zero Hotwire, `rf6`: the Frobenius switch, no ring map).
import Lvm6VBRing
import Lvm6PhBClaims
import Lvm6PhBSpecTyF
import Lvm6CertMA
import Lvm6MultiaffSponge

/-!
# The multiaffinity of the shape-B phases (`MAOKB`)

* `MAOKB iB tyC`
* `commitB_ma`, `spongeBodyB_ma`, `spongeBodyD_ma` (`d2`: the claims on the committed stack), `ringPhaseB_ma`
  (the typed end's is `PhB.typedEndB_ma`, the Frobenius switch's `ProgB.frobEndB_ma`).
* **`maokB iB : MAOKB iB (fun x o ↦ claimsOnStackB (iB x).Ti o)`**.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset
open Lvm6.Ring

theorem commitB_ma :
    RetAll (fun c : StackClaim6 × StackClaim6 ↦ c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
      ProgB.commitB := by
  unfold ProgB.commitB
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun _ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun z ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun y' ↦ ?_) _)
  exact ⟨eqClaim_multiaffine P17B.M (z.take P17B.M) y, eqClaim_multiaffine P17B.M (z.drop P17B.M) y'⟩

theorem isMA_wYB (kc : List E2) : IsMA P17B.M (SPB.wYB kc) := by
  unfold SPB.wYB
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cInB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cInB lk).1 := by
  unfold SPB.cInB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cMB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cMB lk).1 := by
  unfold SPB.cMB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

theorem isMA_cXB (lk : SP.LinkOut) : IsMA P17B.M (SPB.cXB lk).1 := by
  unfold SPB.cXB
  dsimp only
  exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

private theorem laneBlockMA {μ : ℕ} (sl p : List E2) (base : ℕ) :
    IsMA μ (SPB.wLaneB sl p base) :=
  isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

private theorem outWeightMA (μ : ℕ) (o : KBB.SpOutB) : IsMA μ (SPB.cOutB o).1 := by
  let r := o.1
  let sl := o.2.2.1.sl
  have hm : IsMA μ (SPB.wMidB r sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hn : IsMA μ (SPB.wNextB r sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hs : IsMA μ (SPB.wMsgB r sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  let block (t : ℕ) (x : List E2) :=
    eqAtF (r.drop 6) (47 + 64 * t) * SPB.wLaneB (sl.drop 3) (SPB.blkPt r (47 + 64 * t) 6) 200 x +
    eqAtF (r.drop 10) (3 + 4 * t) * SPB.wLaneB (sl.drop 3) (SPB.blkPt r (3 + 4 * t) 10) 200 x
  have blocks (t : ℕ) : IsMA μ (block t) :=
    ((laneBlockMA (sl.drop 3) (SPB.blkPt r (47 + 64 * t) 6) 200).smul (eqAtF (r.drop 6) (47 + 64 * t))).add
      ((laneBlockMA (sl.drop 3) (SPB.blkPt r (3 + 4 * t) 10) 200).smul (eqAtF (r.drop 10) (3 + 4 * t)))
  have hb : IsMA μ (fun x ↦ ∑ t ∈ range 2, block t x) :=
    isMA_finsetSum _ _ fun t _ ↦ blocks t
  let e := eqAtF (sl.take 3) 7
  dsimp only [SPB.cOutB]
  apply IsMA.add
  · apply IsMA.add
    · apply IsMA.add
      · exact hm
      · apply IsMA.smul
        exact (laneBlockMA (sl.drop 3) r 200).add hb
    · exact hn.smul e
  · exact hs.smul e


theorem isMA_cLinkB (kc : List E2) : IsMA P17B.M (SPB.cLinkB kc).1 := by
  have hi : IsMA P17B.M (SPB.wInB kc) := by
    unfold SPB.wInB
    refine isMA_listSum _ _ fun b _ ↦ IsMA.smul _ ?_
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hm (n : ℕ) : IsMA P17B.M (SPB.wMXB kc n) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  exact (((isMA_wYB kc).add hi).add (((hm _).add (hm _)).add (hm _))).add ((isMA_cXB _).smul _)

theorem spongeBodyB_ma :
    RetAll (fun o : SPB.SpOutD × KBB.RideOut ↦ ∀ c ∈ o.1.claims, c.Multiaffine P17B.M) SPB.spongeBodyB := by
  unfold SPB.spongeBodyB
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  show ∀ c ∈ (SPB.spSB o.1 lk).claims, c.Multiaffine P17B.M
  intro c hc
  simp only [SPB.spSB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (outWeightMA _ _).multiaffine
  · exact (isMA_cLinkB _).multiaffine

/-! ### `d2`: the claims on the committed stack -/

private theorem outPMA (μ : ℕ) (o : KBB.SpOutB) : IsMA μ (SPB.cOutP o) := by
  let r := o.1
  let sl := o.2.2.1.sl
  have hm : IsMA μ (SPB.wMidB r sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hn : IsMA μ (SPB.wNextB r sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  let block (t : ℕ) (x : List E2) :=
    eqAtF (r.drop 6) (47 + 64 * t) * SPB.wLaneB (sl.drop 3) (SPB.blkPt r (47 + 64 * t) 6) 200 x +
    eqAtF (r.drop 10) (3 + 4 * t) * SPB.wLaneB (sl.drop 3) (SPB.blkPt r (3 + 4 * t) 10) 200 x
  have blocks (t : ℕ) : IsMA μ (block t) :=
    ((laneBlockMA (sl.drop 3) (SPB.blkPt r (47 + 64 * t) 6) 200).smul (eqAtF (r.drop 6) (47 + 64 * t))).add
      ((laneBlockMA (sl.drop 3) (SPB.blkPt r (3 + 4 * t) 10) 200).smul (eqAtF (r.drop 10) (3 + 4 * t)))
  have hb : IsMA μ (fun x ↦ ∑ t ∈ range 2, block t x) :=
    isMA_finsetSum _ _ fun t _ ↦ blocks t
  let e := eqAtF (sl.take 3) 7
  delta SPB.cOutP
  beta_reduce
  apply IsMA.add
  · apply IsMA.add
    · exact hm
    · apply IsMA.smul
      exact (laneBlockMA (sl.drop 3) r 200).add hb
  · exact hn.smul e

theorem isMA_cOutD (μ : ℕ) (o : KBB.SpOutB) : IsMA μ (SPB.cOutD o).1 := by
  have hs : IsMA μ (SPB.wMsgB o.1 o.2.2.1.sl) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  exact (Dup.isMA_pushW (outPMA μ o)).add (hs.smul (eqAtF (o.2.2.1.sl.take 3) 7))

theorem isMA_cLinkD (kc : List E2) : IsMA P17B.M (SPB.cLinkD kc).1 := by
  have hi : IsMA P17B.M (SPB.wInB kc) := by
    unfold SPB.wInB
    refine isMA_listSum _ _ fun b _ ↦ IsMA.smul _ ?_
    exact isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hm (n : ℕ) : IsMA P17B.M (SPB.wMXB kc n) :=
    isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hp : IsMA P17B.M (SPB.cLinkP kc) := (isMA_wYB kc).add hi
  exact ((Dup.isMA_pushW hp).add (((hm _).add (hm _)).add (hm _))).add ((isMA_cXB _).smul _)

theorem spongeBodyD_ma0 :
    RetAll (fun o : SPB.SpOutD × KBB.RideOut ↦ ∀ c ∈ o.1.claims, c.Multiaffine P17B.M) SPB.spongeBodyD := by
  unfold SPB.spongeBodyD
  refine RetAll.bind (RetAll.of_forall (fun o ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun lk ↦ ?_) _)
  show ∀ c ∈ (SPB.spSD o.1 lk).claims, c.Multiaffine P17B.M
  intro c hc
  simp only [SPB.spSD, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (isMA_cOutD _ _).multiaffine
  · exact (isMA_cLinkD _).multiaffine

/-- Every value a program following a schedule with a postcondition returns satisfies the postcondition. -/
theorem QK.FollowsQ.retAll {α : Type} {Q : α → Prop} :
    ∀ {p : VerifierProgram α} {os : List Op}, QK.FollowsQ Q p os → RetAll Q p
  | .ret _, _, h => h.2
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read k, _, h => fun x ↦ QK.FollowsQ.retAll (p := k x) (h.2 x)
  | .sample k, _, h => fun c ↦ QK.FollowsQ.retAll (p := k c) (h.2 c)
  | .commit _ _ k, _, h => QK.FollowsQ.retAll (p := k) h.2
  | .query _ _ k, _, h => fun r ↦ QK.FollowsQ.retAll (p := k r) (h.2 r)

theorem RetAll.and {α : Type} {P Q : α → Prop} :
    ∀ {p : VerifierProgram α}, RetAll P p → RetAll Q p → RetAll (fun a ↦ P a ∧ Q a) p
  | .ret _, hp, hq => ⟨hp, hq⟩
  | .fail, _, _ => trivial
  | .grind _ k, hp, hq => RetAll.and (p := k) hp hq
  | .read k, hp, hq => fun x ↦ RetAll.and (p := k x) (hp x) (hq x)
  | .sample k, hp, hq => fun c ↦ RetAll.and (p := k c) (hp c) (hq c)
  | .commit _ _ k, hp, hq => RetAll.and (p := k) hp hq
  | .query _ _ k, hp, hq => fun r ↦ RetAll.and (p := k r) (hp r) (hq r)

/-- What every run of the sponge body returns: multiaffine claims, and riders' points of the typed phase's lengths
(21 coordinates each). -/
def SpRetOK (o : SPB.SpOutD × KBB.RideOut) : Prop :=
  (∀ c ∈ o.1.claims, c.Multiaffine P17B.M) ∧ o.2.rx.length = 21 ∧ o.2.ry.length = 21

theorem spongeBodyD_ma : RetAll SpRetOK SPB.spongeBodyD :=
  spongeBodyD_ma0.and (SPB.spongeBodyD_fq []).retAll

theorem ringPhaseB_ma (sh : Shape) (fin : StackClaim6) (st : List StackClaim6)
    (hfin : fin.Multiaffine sh.M) (hst : ∀ c ∈ st, c.Multiaffine sh.M) :
    RetAll (fun c : StackClaim6 => c.Multiaffine sh.M) (ProgB.ringPhaseB sh fin st) := by
  have hfin' : Claim.Mle sh.M fin := (multiaffine_iff_mle sh.M fin).mp hfin
  have hst' : ∀ c ∈ st, Claim.Mle sh.M c := fun c hc => (multiaffine_iff_mle sh.M c).mp (hst c hc)
  unfold ProgB.ringPhaseB
  refine RetAll.bind ?_
  unfold VerifierProgram.require
  split
  · refine RetAll.bind ?_
    refine RetAll.of_forall (fun v => ?_) _
    exact (multiaffine_iff_mle sh.M _).mpr (claimOfBH_mleV sh.M fin st _ hfin' hst')
  · trivial

end Lvm6

namespace Lvm6.V

open LeanVM.Parameters LeanVM.Protocol.Compile

/-- **The multiaffinity the fast shape-B opening needs** (on 22 variables). -/
structure MAOKB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) : Prop where
  commit : RetAll (fun c : StackClaim6 × StackClaim6 => c.1.Multiaffine P17B.M ∧ c.2.Multiaffine P17B.M)
    ProgB.commitB
  sponge : RetAll SpRetOK SPB.spongeBodyD
  typed : ∀ x pB ro, RetAll (fun o : PhB.OutB => ∀ c ∈ tyC x o, c.Multiaffine P17B.M)
    (PhB.typedEndB (iB x).Ti (iB x).pwA ((iB x).pwB pB) (iB x).acc pB ro)
  frob : ∀ sp w, RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.frobEndB sp w)
  ring : ∀ fin st, fin.Multiaffine P17B.M → (∀ c ∈ st, c.Multiaffine P17B.M) →
    RetAll (fun c : StackClaim6 => c.Multiaffine P17B.M) (ProgB.ringPhaseB P17B fin st)

/-- **`MAOKB` at every instance map**, with the typed claims `claimsOnStackB`. -/
theorem maokB (iB : Hdr → ProgB.InstB) : MAOKB iB (fun x o => PhB.claimsOnStackB (iB x).Ti o) where
  commit := commitB_ma
  sponge := spongeBodyD_ma
  typed := fun x pB ro => PhB.typedEndB_ma _ _ _ _ _ ro P17B.M
  frob := ProgB.frobEndB_ma
  ring := ringPhaseB_ma P17B

end Lvm6.V
