import Lvm6QLinkP17
import Lvm6QKWire
import MultiproofPlan
import Lvm6QltF
namespace Multiproof.SmallCaps
open Lvm6 Lvm6.Q Multiproof.Plan
def signedFrom (start:Nat) (remaining:List PE6):List Open6Q→List PE6
  | [] => remaining
  | o :: rest =>
    let count:=(1 + o.path) * o.t
    let gap:=o.i0 - start
    remaining.take gap ++ openingLayerEntries o ++
      signedFrom (o.i0 + count) (remaining.drop (gap + count)) rest
noncomputable def signedPlan:List PE6:=signedFrom 0 planP17 opensTabP17
def physicalPlan:List PE6:=signedFrom 0 (planOf P17) opensP17
theorem physicalPlan_eq:physicalPlan=signedPlan:=by
  rw [physicalPlan,signedPlan,planOf_P17_eq,opensP17_eq]
def openWidths (o:Open6Q):Nat:=(1 + o.path) * o.t
def checkLanes (P:List PE6) (o:Open6Q):Bool :=
  let offsets:=(offsL P 1).map (· / 8)
  let base:=offsets.getD o.i0 0
  let actual:=(offsets.drop o.i0).take (openWidths o)
  let expected:=(List.range (openWidths o)).map fun i => entryStart base o (i % o.t) (i / o.t)
  actual == expected

-- Each of these checks reads the same 3,340 entries. Prove them together
-- so that the kernel can share the evaluation of the opening schedule.
private theorem known_windows (i:Nat) :
    opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o) =
      ((Nat.ble 992 i && Nat.blt i 2176) ||
        ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331))) := by
  simp only [opensTabP17,List.any_cons,List.any_nil,Bool.or_false,Memo.decide_le,Memo.decide_lt]
  <;> rfl
private theorem plan_checks_of (p:List PE6) (h:
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6F p=true ∧
    qOkS6F p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      ((Nat.ble 992 i && Nat.blt i 2176) ||
        ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331))))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  simp only [streamOkL6_eq_F,qOkS6_eq_F,known_windows]
  exact h
private theorem compare_range (f : Nat → Nat) (xs : List Nat) (n i : Nat) :
    (xs.take n == (List.range' i n).map f) =
    Nat.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true)
      (fun _ next ys j => List.casesOn (motive := fun _ => Bool) ys false
        (fun y rest => (y == f j) && next rest (Nat.add j 1))) n xs i := by
  induction n generalizing xs i with
  | zero => simp only [List.take_zero,List.range'_zero,List.map_nil] <;> rfl
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.take_succ_cons,List.cons_beq_cons,ih] <;> rfl
private theorem raw_map (p : List PE6) (b : Nat) :
    (offsL p b).map (· / 8) =
      List.rec (motive := fun _ => Nat → List Nat) (fun a => [Nat.div a 8])
        (fun x _ next a => Nat.div a 8 :: next (Nat.add (Nat.add a 40) x.len)) p b := by
  induction p generalizing b with
  | nil => rfl
  | cons x p ih => rw [offsL,List.map_cons,ih] <;> rfl
private theorem lanes_fold (p : List PE6) :
    checkLanes p =
    fun o =>
      let offsets := List.rec (motive := fun _ => Nat → List Nat)
        (fun b => [Nat.div b 8])
        (fun x _ next b => Nat.div b 8 :: next (Nat.add (Nat.add b 40) x.len)) p 1
      let base := offsets.getD o.i0 0
      Nat.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next ys j => List.casesOn (motive := fun _ => Bool) ys false
          (fun y rest => (Nat.beq y (Nat.add base
            (let slot:=Nat.div j o.t
             let row:=Nat.mod j o.t
             let width:=Nat.add 5 (Nat.div o.row 8)
             if slot=0 then Nat.mul row width
             else Nat.add (Nat.mul o.t width) (Nat.mul (Nat.add (Nat.mul (Nat.sub slot 1) o.t) row) 13)))) &&
            next rest (Nat.add j 1))) (openWidths o) (offsets.drop o.i0) 0 := by
  funext o
  unfold checkLanes
  dsimp only
  rw [List.range_eq_range',compare_range,raw_map]
  <;> rfl
private theorem signed_lane_bundle (p:List PE6) (f:Open6Q → Bool) (hf:checkLanes p=f) (h:
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6F p=true ∧
    qOkS6F p opensTabP17 16 6 11=true ∧
    (opensTabP17.all f)=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      ((Nat.ble 992 i && Nat.blt i 2176) ||
        ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331))))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  subst f
  exact plan_checks_of p h
private theorem joint_lane_bundle (p:List PE6) (f:Open6Q → Bool) (hf:checkLanes p=f) (h:
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
        entryOk6F p e i && (!e.k.isOpen ||
          ((Nat.ble 992 i && Nat.blt i 2176) ||
            ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) &&
        rest (Nat.add i 1)) p 0=true ∧
    qOkS6F p opensTabP17 16 6 11=true ∧
    (opensTabP17.all f)=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  have ok:=entry_stream_fold p (fun (e,i) => !e.k.isOpen ||
      ((Nat.ble 992 i && Nat.blt i 2176) ||
        ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) h.2.2.1
  exact signed_lane_bundle p f hf
    ⟨h.1,h.2.1,ok.1,h.2.2.2.1,h.2.2.2.2.1,ok.2,h.2.2.2.2.2⟩
private theorem count_bundle (p:List PE6) (f:Open6Q → Bool) (hf:checkLanes p=f) (h:
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
        entryOk6F p e i && (!e.k.isOpen ||
          ((Nat.ble 992 i && Nat.blt i 2176) ||
            ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) &&
        rest (Nat.add i 1)) p 0=true ∧
    (Nat.ble (2 + List.rec (motive:=fun _ => Nat) 0
        (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) p +
        (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)) (2 ^ 11) &&
      Nat.ble (410816 / 8 + 17) (2 ^ 16) && Nat.ble (17 * Lvm.QLink.nBlk 410816 + 4) (2 ^ 16) &&
      p.all (fun e => Nat.blt e.len (2 ^ 64)) &&
      (List.range (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)).all
        (fun k => Nat.blt (Lvm.QLink.padLane 410816 (410816 / 8 + k)) (2 ^ 64)) &&
      opensTabP17.all (fun o => Nat.ble 1 o.path && Nat.blt o.path o.h &&
        (Lvm.QLink.pchunks o.t).all (fun c => Nat.ble c.2 6) &&
        Nat.ble (eLane6F p o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path)) (2 ^ 16) &&
        Nat.blt o.row (2 ^ 64)))=true ∧
    (opensTabP17.all f)=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  refine joint_lane_bundle p f hf ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  rw [qOkS6F,qlt_read_count,h.2.1]
  exact h.2.2.2.1
private theorem folded_bundle (p:List PE6) (f:Open6Q → Bool) (hf:checkLanes p=f) (h:
    p.length=3340 ∧
    1+List.rec (motive:=fun _ => ℕ) 0 (fun e _ n => Nat.add (Nat.add 40 e.len) n) p=410816 ∧
    List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
        entryOk6F p e i && (!e.k.isOpen ||
          ((Nat.ble 992 i && Nat.blt i 2176) ||
            ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) &&
        rest (Nat.add i 1)) p 0=true ∧
    (Nat.ble (2 + List.rec (motive:=fun _ => Nat) 0
        (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) p +
        (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)) (2 ^ 11) &&
      Nat.ble (410816 / 8 + 17) (2 ^ 16) && Nat.ble (17 * Lvm.QLink.nBlk 410816 + 4) (2 ^ 16) &&
      p.all (fun e => Nat.blt e.len (2 ^ 64)) &&
      (List.range (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)).all
        (fun k => Nat.blt (Lvm.QLink.padLane 410816 (410816 / 8 + k)) (2 ^ 64)) &&
      opensTabP17.all (fun o => Nat.ble 1 o.path && Nat.blt o.path o.h &&
        (Lvm.QLink.pchunks o.t).all (fun c => Nat.ble c.2 6) &&
        Nat.ble (eLane6F p o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path)) (2 ^ 16) &&
        Nat.blt o.row (2 ^ 64)))=true ∧
    (opensTabP17.all f)=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  exact count_bundle p f hf ⟨h.1,(Lvm6.QK.W.hashedLen6_fold p).trans h.2.1,h.2.2⟩
private theorem bounded_lanes (p:List PE6) (f:Open6Q → Bool) (hf:checkLanes p=f) (h:
    p.length=3340 ∧
    1+List.rec (motive:=fun _ => ℕ) 0 (fun e _ n => Nat.add (Nat.add 40 e.len) n) p=410816 ∧
    List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
      (fun e _ rest i => (Nat.beq i 0 || Nat.beq (Nat.mod e.len 8) 0) &&
        entryOk6F p e i && (!e.k.isOpen ||
          ((Nat.ble 992 i && Nat.blt i 2176) ||
            ((Nat.ble 2207 i && Nat.blt i 2882) || (Nat.ble 2896 i && Nat.blt i 3331)))) &&
        rest (Nat.add i 1)) p 0=true ∧
    (Nat.ble (2 + List.rec (motive:=fun _ => Nat) 0
        (fun e _ n => match e.k with | .fs .. | .seed => Nat.succ n | _ => n) p +
        (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)) (2 ^ 11) &&
      Nat.ble (410816 / 8 + 17) (2 ^ 16) && Nat.ble (17 * Lvm.QLink.nBlk 410816 + 4) (2 ^ 16) &&
      (List.range (17 * Lvm.QLink.nBlk 410816 - 410816 / 8)).all
        (fun k => Nat.blt (Lvm.QLink.padLane 410816 (410816 / 8 + k)) (2 ^ 64)) &&
      opensTabP17.all (fun o => Nat.ble 1 o.path && Nat.blt o.path o.h &&
        (Lvm.QLink.pchunks o.t).all (fun c => Nat.ble c.2 6) &&
        (Nat.ble o.ce 3340 && Nat.ble (410816 / 8 + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path)) (2 ^ 16)) &&
        Nat.blt o.row (2 ^ 64)))=true ∧
    (opensTabP17.all f)=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true) :
    p.length=3340 ∧
    hashedLen6 p=410816 ∧
    streamOkL6 p=true ∧
    qOkS6 p opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes p))=true ∧
    p.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤p.length))=true := by
  refine folded_bundle p f hf ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
  have hash : hashedLen6 p=410816 := (Lvm6.QK.W.hashedLen6_fold p).trans h.2.1
  have lengths:p.all (fun e => Nat.blt e.len (2 ^ 64))=true:=by
    apply List.all_eq_true.mpr
    intro e he
    obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp he
    have upper:=entry6_end p hi
    rw [List.getD_eq_getElem _ _ hi,hash] at upper
    exact Nat.blt_eq.mpr (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) upper) (by decide))
  have ok:=h.2.2.2.1
  simp only [lengths,Bool.and_true,Bool.and_eq_true] at ok ⊢
  refine ⟨ok.1,List.all_eq_true.mpr ?_⟩
  intro o ho
  have cert:=List.all_eq_true.mp ok.2 o ho
  simp only [Bool.and_eq_true,Nat.ble_eq] at cert ⊢
  have ce:o.ce≤p.length:=h.1.symm ▸ cert.1.2.1
  have le:=bOff6_mono p ce (Nat.le_refl _)
  rw [bOff6_end,hash] at le
  refine ⟨⟨cert.1.1,?_⟩,cert.2⟩
  rw [← eLane6_eq_F,eLane6]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.div_le_div_right le) _) _) _) cert.1.2.2
private theorem signedPlanChecks :
    signedPlan.length=3340 ∧
    hashedLen6 signedPlan=410816 ∧
    streamOkL6 signedPlan=true ∧
    qOkS6 signedPlan opensTabP17 16 6 11=true ∧
    (opensTabP17.all (checkLanes signedPlan))=true ∧
    signedPlan.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true ∧
    opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤signedPlan.length))=true := by
  exact bounded_lanes signedPlan _ (lanes_fold signedPlan) (by decide +kernel)

theorem signedCount:signedPlan.length=3340 :=
  signedPlanChecks.1
theorem signedGeometry:hashedLen6 signedPlan=410816 :=
  signedPlanChecks.2.1
theorem signedWords:Lvm.KSponge.nBlk (hashedLen6 signedPlan)=3021:=by
  rw [signedGeometry]
  decide +kernel
theorem signedStream:streamOkL6 signedPlan=true :=
  signedPlanChecks.2.2.1
noncomputable def openMetadata:List (Nat × Nat × Nat) :=
  opensTabP17.map fun o => (eLane6 signedPlan o.i0,o.t * 13,o.path)
theorem signedQOk:qOkS6 signedPlan opensTabP17 16 6 11=true :=
  signedPlanChecks.2.2.2.1

theorem lanesChecked:(opensTabP17.all (checkLanes signedPlan))=true :=
  signedPlanChecks.2.2.2.2.1
theorem coverageChecked :
    signedPlan.zipIdx.all (fun (e,i) => !e.k.isOpen ||
      opensTabP17.any (fun o => o.i0≤ i && i < o.i0 + openWidths o))=true :=
  signedPlanChecks.2.2.2.2.2.1
theorem opening_bounds:opensTabP17.all (fun o =>
    decide (1≤o.i0∧o.i0 + openWidths o≤signedPlan.length))=true :=
  signedPlanChecks.2.2.2.2.2.2
end Multiproof.SmallCaps
