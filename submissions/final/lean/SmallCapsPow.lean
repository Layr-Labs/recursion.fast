import SmallCapsLayerStatic
import MultiproofCircuitLink
import Lvm6QltF
import MultiproofCanonical
import MultiproofReplace

-- SmallCapsSiteChecks.lean
section
namespace Multiproof.SmallCaps
open Lvm6 Lvm6.Q Multiproof.Plan
def checkKinds (P:List PE6) (o:Open6Q):Bool :=
  ((P.drop o.i0).take (openWidths o)) == openingLayerEntries o
theorem kfix_sf_window (A R:List PE6) (o:Open6Q) (rest:List Open6Q) (hA:A.length≤o.i0)
    (hR:o.i0≤A.length + R.length) :
    ((A ++ signedFrom A.length R (o :: rest)).drop o.i0).take ((1 + o.path) * o.t) =
      openingLayerEntries o:=by
  have hl:(A ++ R.take (o.i0 - A.length)).length=o.i0:=by simp; omega
  simp only [signedFrom]
  rw [← List.append_assoc,← List.append_assoc,List.append_assoc _ (openingLayerEntries o),List.drop_append,
    List.drop_of_length_le (by omega),hl,Nat.sub_self,List.drop_zero,List.nil_append,List.take_append,
    openingLayerEntries_length,List.take_of_length_le (by simp),Nat.sub_self,List.take_zero,
    List.append_nil]
theorem kfix_sf_step (A R:List PE6) (o:Open6Q) (rest:List Open6Q) (hA:A.length≤o.i0)
    (hR:o.i0 + (1 + o.path) * o.t≤A.length + R.length) :
    ∃ A' R':List PE6,A'.length=o.i0 + (1 + o.path) * o.t∧A'.length + R'.length=A.length + R.length ∧
      A ++ signedFrom A.length R (o :: rest)=A' ++ signedFrom A'.length R' rest:=by
  refine ⟨A ++ R.take (o.i0 - A.length) ++ openingLayerEntries o,
    R.drop (o.i0 - A.length + (1 + o.path) * o.t),?_,?_,?_⟩
  · simp; omega
  · simp; omega
  · have e:(A ++ R.take (o.i0 - A.length) ++ openingLayerEntries o).length=o.i0 + (1 + o.path) * o.t:=by
      simp; omega
    rw [e]; simp only [signedFrom,List.append_assoc]
theorem kfix_kinds3 (P:List PE6) (a b c:Open6Q) (hab:a.i0 + (1 + a.path) * a.t≤b.i0)
    (hbc:b.i0 + (1 + b.path) * b.t≤c.i0) (hc:c.i0 + (1 + c.path) * c.t≤P.length) :
    [a,b,c].all (checkKinds (signedFrom 0 P [a,b,c]))=true:=by
  have k (o:Open6Q) (A:List PE6) (hw:(A.drop o.i0).take ((1 + o.path) * o.t)=openingLayerEntries o) :
      checkKinds A o=true:=by
    unfold checkKinds openWidths; rw [hw]; exact beq_self_eq_true _
  have w0:=kfix_sf_window [] P a [b,c] (by simp) (by simp; omega)
  obtain ⟨A1,R1,l1,s1,e1⟩:=kfix_sf_step [] P a [b,c] (by simp) (by simp; omega)
  have w1:=kfix_sf_window A1 R1 b [c] (by omega) (by simp at s1; omega)
  obtain ⟨A2,R2,l2,s2,e2⟩:=kfix_sf_step A1 R1 b [c] (by omega) (by simp at s1; omega)
  have w2:=kfix_sf_window A2 R2 c [] (by omega) (by simp at s1; omega)
  have hs:signedFrom 0 P [a,b,c]=[] ++ signedFrom ([]:List PE6).length P [a,b,c] :=
    (List.nil_append _).symm
  rw [List.all_cons,List.all_cons,List.all_cons,List.all_nil,hs,k a _ w0,e1,k b _ w1,e2,k c _ w2]
  rfl
private theorem canonical_plan_length:planP17.length=3340:=by decide +kernel
theorem kindsChecked:(opensTabP17.all (checkKinds signedPlan))=true :=
  kfix_kinds3 planP17 _ _ _ (by decide) (by decide) (by rw [canonical_plan_length]; decide)
end Multiproof.SmallCaps
end

-- SmallCapsSites.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open Lvm6 Lvm6.Q Multiproof.Plan
theorem checkKinds_at {P:List PE6} {o:Open6Q} (check:checkKinds P o=true)
    {row slot:Nat} (hr:row < o.t) (hs:slot≤o.path) :
    P.getD (o.i0 + Geometry.layerIndex o.t row slot) default=openingKind o row slot:=by
  have h:=(beq_iff_eq.mp check)
  change ((P.drop o.i0).take (openWidths o))=openingLayerEntries o at h
  have indexBound:Geometry.layerIndex o.t row slot < openWidths o:=by
    unfold Geometry.layerIndex openWidths
    have hh:=Nat.mul_le_mul_right o.t (show slot + 1≤1 + o.path by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  rw [openingKind,← openingLayerEntries_getD o hr (by omega),← h]
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take,
    if_pos indexBound,List.getElem?_drop]
private theorem offsets_length (P:List PE6) (start:Nat) :
    (offsL P start).length=P.length + 1:=by
  induction P generalizing start with
  | nil => rfl
  | cons a rest ih => simp [offsL,ih]
theorem checkLanes_at {P:List PE6} {o:Open6Q} (check:checkLanes P o=true)
    {row slot:Nat} (hr:row < o.t) (hs:slot≤o.path)
    (head:o.i0≤P.length) (here:o.i0 + Geometry.layerIndex o.t row slot≤P.length) :
    eLane6 P (o.i0 + Geometry.layerIndex o.t row slot)=entryStart (eLane6 P o.i0) o row slot:=by
  let offsets:=(offsL P 1).map (· / 8)
  have hmatch:=beq_iff_eq.mp check
  change (offsets.drop o.i0).take (openWidths o) =
    (List.range (openWidths o)).map (fun i => entryStart (offsets.getD o.i0 0) o (i % o.t) (i / o.t)) at hmatch
  have read (i:Nat) (h:i≤P.length):offsets.getD i 0=eLane6 P i:=by
    have h1:i < (offsL P 1).length:=by rw [offsets_length]; omega
    have h2:i < offsets.length:=by simpa [offsets] using h1
    have eq:=offsL_getD P 1 i
    rw [Nat.min_eq_left h] at eq
    rw [List.getD_eq_getElem offsets 0 h2,show offsets[i]=((offsL P 1)[i] / 8) from List.getElem_map _,
      ← List.getD_eq_getElem (offsL P 1) 0 h1,eq]
    rfl
  let index:=Geometry.layerIndex o.t row slot
  have good:index < openWidths o:=by
    unfold index Geometry.layerIndex openWidths
    have hh:=Nat.mul_le_mul_right o.t (show slot + 1≤1 + o.path by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have result:=congrArg (fun arr:List Nat => arr.getD index 0) hmatch
  have a:(offsets.drop o.i0 |>.take (openWidths o)).getD index 0=offsets.getD (o.i0 + index) 0:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos good,List.getElem?_drop,← List.getD_eq_getElem?_getD]
  have rhs:((List.range (openWidths o)).map fun i => entryStart (offsets.getD o.i0 0) o (i % o.t) (i / o.t)).getD index 0 =
      entryStart (offsets.getD o.i0 0) o row slot:=by
    rw [List.getD_eq_getElem _ _ (by simpa using good),List.getElem_map,List.getElem_range]
    have hpos:0 < o.t:=by omega
    simp [index,Geometry.layerIndex,Nat.mul_comm slot o.t,Nat.mul_add_div hpos,
      Nat.add_mod,Nat.mod_eq_of_lt hr,Nat.div_eq_of_lt hr]
  rw [a,rhs,read o.i0 head,read (o.i0 + index) here] at result
  exact result
theorem parent_at_opening {o:Open6Q} (ho:o∈opensTabP17) {i:Nat}
    (lo:o.i0 + o.t≤ i) (hi:i < o.i0 + openWidths o) :
    parentEntry opensTabP17 i=i - o.t:=by
  simp only [opensTabP17,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with h | h | h
  · subst o
    change 1066≤ i at lo
    change i < 2176 at hi
    simp [parentEntry,opensTabP17,lo,hi]
  · subst o
    change 2252≤ i at lo
    change i < 2882 at hi
    simp [parentEntry,opensTabP17,lo,hi,show ¬ i < 2176 by omega]
  · subst o
    change 2925≤ i at lo
    change i < 3331 at hi
    simp [parentEntry,opensTabP17,lo,hi,show ¬ i < 2176 by omega,show ¬ i < 2882 by omega]
theorem signedSites:OpeningSites signedPlan opensTabP17 (parentEntry opensTabP17):=by
  intro i hi he
  have memz:(signedPlan.getD i default,i)∈signedPlan.zipIdx:=by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have covered:=(List.all_eq_true.mp coverageChecked) _ memz
  simp only [he,Bool.not_true,Bool.false_or] at covered
  obtain ⟨o,ho,hm⟩:=List.any_eq_true.mp covered
  have shape:=List.all_eq_true.mp opening_bounds _ ho
  simp only [decide_eq_true_eq] at shape
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨k,hk,x⟩:=List.mem_iff_getElem.mp ho
  have hoPos:opensTabP17.getD k default=o:=by
    rwa [List.getD_eq_getElem _ _ hk]
  let row:=(i - o.i0) % o.t
  let slot:=(i - o.i0) / o.t
  have ht:0 < o.t:=by
    by_contra! eq
    simp [openWidths,Nat.eq_zero_of_le_zero eq] at hm
    omega
  have hr:row < o.t:=Nat.mod_lt _ ht
  have hs:slot≤o.path:=by
    have lim:i - o.i0 < (1 + o.path) * o.t:=by
      have upper:=hm.2
      unfold openWidths at upper
      omega
    have:=(Nat.div_lt_iff_lt_mul ht).2 lim
    dsimp [slot]
    omega
  have eqi:i=o.i0 + Geometry.layerIndex o.t row slot:=by
    unfold Geometry.layerIndex row slot
    rw [Nat.div_add_mod',Nat.add_sub_of_le hm.1]
  have hkinds:=(List.all_eq_true.mp kindsChecked) _ ho
  have hlanes:=(List.all_eq_true.mp lanesChecked) _ ho
  refine ⟨k,o,row,slot,hk,hoPos,hr,hs,by omega,?_,?_,?_⟩
  · rw [eqi]
    exact checkKinds_at hkinds hr hs
  · rw [eqi]
    exact checkLanes_at hlanes hr hs (by omega) (by omega)
  · intro hnonzero
    have positive:o.i0 + o.t≤ i:=by
      rw [eqi,Geometry.layerIndex]
      have:=Nat.mul_le_mul_right o.t (Nat.one_le_iff_ne_zero.mpr hnonzero)
      simp only [Nat.one_mul] at this
      omega
    have previous:=parent_at_opening ho positive hm.2
    have parent_lt:parentEntry opensTabP17 i < i:=by rw [previous]; omega
    refine ⟨parent_lt,?_⟩
    have eqslot:slot - 1 + 1=slot:=Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hnonzero)
    have priorEq:parentEntry opensTabP17 i=o.i0 + Geometry.layerIndex o.t row (slot - 1):=by
      rw [previous]
      calc
        i - o.t=o.i0 + Geometry.layerIndex o.t row slot - o.t:=congrArg (· - o.t) eqi
        _=_:=by simpa only [eqslot] using previous_slot o.i0 o.t row (slot - 1)
    rw [ansLane6,if_neg (by rw [priorEq]; omega),priorEq,
      checkLanes_at hlanes hr (by omega) (by omega) (by rw [← priorEq]; omega),
      checkKinds_at hkinds hr (by omega),entryAnswer,openingKind]
    split <;> norm_num
end Multiproof.SmallCaps
end

-- SmallCapsMap.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open Lvm6 Lvm6.Q Multiproof.Plan
def inside (o:Open6Q) (i:Nat):Prop:=o.i0≤ i∧i < o.i0 + width o
instance insideDecidable (o:Open6Q) (i:Nat):Decidable (inside o i):=by
  unfold inside
  infer_instance
def o0:Open6Q:=⟨992,74,216,15,20,978,6,2,32⟩
def o1:Open6Q:=⟨2207,45,256,14,18,2199,7,960,32⟩
def o2:Open6Q:=⟨2896,29,256,14,17,2891,7,2185,32⟩
theorem opensConcrete:opensTabP17=[o0,o1,o2]:=rfl
def sendWithin (o:Open6Q) (i:Nat):Nat :=
  o.i0 + Geometry.toLayers o.t (1 + o.path) (i - o.i0)
def toSigned (i:Nat):Nat :=
  if inside o0 i then sendWithin o0 i
  else if inside o1 i then sendWithin o1 i
  else if inside o2 i then sendWithin o2 i
  else i
theorem toSigned_inside {i:Nat} {o:Open6Q} (ho:o∈opensTabP17) (hi:inside o i) :
    toSigned i=sendWithin o i:=by
  simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [toSigned,hi]
  · have h0 : ¬ inside o0 i:=by
      change ¬ (992≤ i∧i < 2176)
      change 2207≤ i∧i < 2882 at hi
      omega
    simp [toSigned,h0,hi]
  · have h0 : ¬ inside o0 i:=by
      change ¬ (992≤ i∧i < 2176)
      change 2896≤ i∧i < 3331 at hi
      omega
    have h1 : ¬ inside o1 i:=by
      change ¬ (2207≤ i∧i < 2882)
      change 2896≤ i∧i < 3331 at hi
      omega
    simp [toSigned,h0,h1,hi]
theorem toSigned_outside {i:Nat} (hi : ∀ o∈opensTabP17,¬ inside o i) :
    toSigned i=i:=by
  simp only [opensConcrete] at hi
  simp [toSigned,hi o0 (by simp),hi o1 (by simp),hi o2 (by simp)]
theorem row_index_inside {o:Open6Q} {row slot:Nat}
    (hr:row < o.t) (hs:slot≤o.path) :
    inside o (o.i0 + Geometry.rowIndex (1 + o.path) row slot):=by
  unfold inside Geometry.rowIndex width
  constructor
  · omega
  · have h:=Nat.mul_le_mul_right (1 + o.path) (show row + 1≤o.t by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm o.t] at h
    omega
theorem lay_index_inside {o:Open6Q} {row slot:Nat}
    (hr:row < o.t) (hs:slot≤o.path) :
    inside o (o.i0 + Geometry.layerIndex o.t row slot):=by
  unfold inside Geometry.layerIndex width
  constructor
  · omega
  · have h:=Nat.mul_le_mul_right o.t (show slot + 1≤1 + o.path by omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
theorem toSigned_at {o:Open6Q} (ho:o∈opensTabP17) {row slot:Nat}
    (hr:row < o.t) (hs:slot≤o.path) :
    toSigned (o.i0 + Geometry.rowIndex (1 + o.path) row slot) =
      o.i0 + Geometry.layerIndex o.t row slot:=by
  rw [toSigned_inside ho (row_index_inside hr hs),sendWithin,Nat.add_sub_cancel_left,
    Geometry.toLayers_at _ (by omega)]
theorem rowCoordinates {o:Open6Q} {i:Nat} (h:inside o i) :
    ∃ row slot,row < o.t∧slot≤o.path∧i=o.i0 + Geometry.rowIndex (1 + o.path) row slot:=by
  unfold inside width at h
  refine ⟨(i - o.i0) / (1 + o.path),(i - o.i0) % (1 + o.path),?_,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm]
    omega
  · have:=Nat.mod_lt (i - o.i0) (show 0 < 1 + o.path by omega)
    omega
  · rw [Geometry.rowIndex,Nat.div_add_mod',Nat.add_sub_of_le h.1]
theorem rawCount:planP17.length=3340:=canonical_plan_length
theorem kfix_rg_append (A Q:List PE6) (o:Open6Q) (hA:A.length≤o.i0) :
    replaceGroup (A ++ Q) o =
      A ++ (Q.take (o.i0 - A.length) ++ openingLayerEntries o ++ Q.drop (o.i0 - A.length + width o)):=by
  unfold replaceGroup
  rw [List.take_append,List.drop_append,List.take_of_length_le hA,
    List.drop_of_length_le (by omega),List.nil_append,
    show o.i0 + width o - A.length=o.i0 - A.length + width o by omega]
  simp only [List.append_assoc]
theorem kfix_signed3 (P:List PE6) (a b c:Open6Q) (hab:a.i0 + width a≤b.i0)
    (hbc:b.i0 + width b≤c.i0) (hc:c.i0 + width c≤P.length) :
    signedFrom 0 P [a,b,c]=replaceGroup (replaceGroup (replaceGroup P a) b) c:=by
  have ha:(P.take a.i0).length=a.i0:=by simp; unfold width at hab hbc hc; omega
  have e1:=kfix_rg_append [] P a (by simp)
  simp only [List.nil_append,List.length_nil,Nat.sub_zero] at e1
  rw [e1]
  have l1:(P.take a.i0 ++ openingLayerEntries a).length=a.i0 + width a:=by
    simp only [List.length_append,ha,openingLayerEntries_length,width]
  rw [kfix_rg_append _ _ b (by omega),l1]
  have l2:(P.take a.i0 ++ openingLayerEntries a ++
      ((P.drop (a.i0 + width a)).take (b.i0 - (a.i0 + width a)) ++ openingLayerEntries b)).length
      = b.i0 + width b:=by
    simp only [List.length_append,ha,openingLayerEntries_length,List.length_take,List.length_drop,width]
    unfold width at hab hbc hc; omega
  rw [show ∀ X Y Z W:List PE6,X ++ (Y ++ Z ++ W)=(X ++ (Y ++ Z)) ++ W by intros; simp,
    kfix_rg_append _ _ c (by omega),l2]
  simp only [signedFrom,List.append_assoc,Nat.sub_zero,width]
theorem signedReplaced :
    signedPlan=replaceGroup (replaceGroup (replaceGroup planP17 o0) o1) o2 :=
  kfix_signed3 planP17 o0 o1 o2 (by decide) (by decide) (by rw [rawCount]; decide)
theorem rawOutside_same {i:Nat} (hi : ∀ o∈opensTabP17,¬ inside o i) :
    signedPlan.getD i default=planP17.getD i default:=by
  have h0:o0.i0 + width o0≤planP17.length:=by rw [rawCount]; decide +kernel
  have h1:o1.i0 + width o1≤(replaceGroup planP17 o0).length:=by
    rw [replace_length _ _ h0,rawCount]
    decide +kernel
  have h2:o2.i0 + width o2≤(replaceGroup (replaceGroup planP17 o0) o1).length:=by
    rw [replace_length _ _ h1,replace_length _ _ h0,rawCount]
    decide +kernel
  have one (P:List PE6) (o:Open6Q) (ho:o∈opensTabP17)
      (fit:o.i0 + width o≤P.length):(replaceGroup P o).getD i default=P.getD i default:=by
    have outside:=hi o ho
    unfold inside at outside
    by_cases before:i < o.i0
    · exact replace_earlier P o before (by omega)
    · exact replace_later P o (by omega) (by omega)
  rw [signedReplaced,one _ o2 (by simp [opensConcrete]) h2,
    one _ o1 (by simp [opensConcrete]) h1,one _ o0 (by simp [opensConcrete]) h0]
theorem rawOpenOK:opensOK planP17 opensTabP17=true:=by
  rw [← planOf_P17_eq,← opensP17_eq]
  exact opensOKP17
theorem signedSameEntry (i:Nat) (hi:i < planP17.length) :
    toSigned i < signedPlan.length∧signedPlan.getD (toSigned i) default=planP17.getD i default:=by
  by_cases opened : ∃ o∈opensTabP17,inside o i
  · obtain ⟨o,ho,h⟩:=opened
    obtain ⟨r,y,hr,hy,ei⟩:=rowCoordinates h
    have addr:toSigned i=o.i0 + Geometry.layerIndex o.t r y:=by
      rw [ei]
      exact toSigned_at ho hr hy
    have lim:=(List.all_eq_true.mp opening_bounds) _ ho
    simp only [decide_eq_true_eq] at lim
    have a:=lay_index_inside hr hy
    unfold inside width at a
    unfold openWidths at lim
    refine ⟨by rw [addr]; omega,?_⟩
    rw [addr,checkKinds_at (List.all_eq_true.mp kindsChecked _ ho) hr hy,ei]
    unfold Geometry.rowIndex
    rw [opensOK_at rawOpenOK ho (by
      have hh:=Nat.mul_le_mul_right (1 + o.path) (show r + 1≤o.t by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega),o.plan_getD hr (by omega)]
    rfl
  · have outside : ∀ o∈opensTabP17,¬ inside o i:=fun o ho h => opened ⟨o,ho,h⟩
    rw [toSigned_outside outside]
    exact ⟨by rw [signedCount,← rawCount]; exact hi,rawOutside_same outside⟩
noncomputable def referenceIndices (x:PE6 × Nat):Bool :=
  let (entry,i):=x
  match entry.k with
  | .fs st _ => decide (st < 3340∧toSigned st=st)
  | .node pd _ _ _ cap =>
    decide (pd < 3340∧toSigned pd=pd∧i≠0 ∧
      toSigned (i - 1)=parentEntry opensTabP17 (toSigned i)) &&
    match cap with
    | none => true
    | some (ce,_,_) => decide (ce < 3340∧toSigned ce=ce)
  | _ => true
end Multiproof.SmallCaps
end

-- SmallCapsLink.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.Q Multiproof.Plan
noncomputable def semanticTrace (ws:List Word):Trace :=
  toCanonical planP17.length toSigned (decode6 signedPlan ws)
noncomputable def physicalTrace (ws:List Word):Trace:=decode6 signedPlan ws
section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
def powOffsets (e:PE6 × Nat) (ends:Nat × Nat):Bool :=
  match e.1.k with
  | .fs _ _ => decide (toSigned e.2=e.2∧ends.1=ends.2)
  | _ => true
noncomputable def powAddressesAgree:Bool :=
  (List.zipWith powOffsets planP17.zipIdx ((offsL planP17 1).zip (offsL signedPlan 1))).all id
private theorem simultaneous_plan {xs ys:List PE6} (h:xs.length=ys.length) (i a b:Nat) :
    ((xs.zipIdx i).all referenceIndices=true ∧
      (List.zipWith powOffsets (xs.zipIdx i) ((offsL xs a).zip (offsL ys b))).all id=true) ↔
    List.rec (motive:=fun _ => List PE6 → Nat → Nat → Nat → Bool) (fun _ _ _ _ => true)
      (fun x _ next zs j u v => List.casesOn (motive:=fun _ => Bool) zs false
        (fun z rest => (referenceIndices (x,j) && powOffsets (x,j) (u,v)) &&
          next rest (j+1) (u+40+x.len) (v+40+z.len))) xs ys i a b = true := by
  induction xs generalizing ys i a b with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht:xs.length=ys.length:=Nat.succ.inj h
      rw [List.zipIdx_cons,List.all_cons,offsL,offsL,List.zip_cons_cons,List.zipWith_cons_cons,List.all_cons]
      dsimp only [id]
      simp only [Bool.and_eq_true]
      rw [← ih ht (i+1) (a+40+x.len) (b+40+y.len)]
      exact ⟨fun t => ⟨⟨t.1.1,t.2.1⟩,t.1.2,t.2.2⟩,fun t => ⟨⟨t.1.1,t.2.1⟩,t.1.2,t.2.2⟩⟩
private theorem rawPlanChecks :
    planP17.zipIdx.all referenceIndices=true ∧ powAddressesAgree=true:=by
  exact (simultaneous_plan (xs:=planP17) (ys:=signedPlan)
    (canonical_plan_length.trans signedCount.symm) 0 1 1).mpr (by decide +kernel)
end
theorem referencesChecked:planP17.zipIdx.all referenceIndices=true:=
  rawPlanChecks.1
theorem reference_at {i:Nat} (hi:i < planP17.length) :
    referenceIndices (planP17.getD i default,i)=true:=by
  apply (List.all_eq_true.mp referencesChecked)
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
theorem signedScheduleMap :
    ScheduleMap planP17 signedPlan toSigned (parentEntry opensTabP17):=by
  refine ⟨fun i hi => (signedSameEntry i hi).1,fun i hi => (signedSameEntry i hi).2,?_,?_,?_⟩
  · decide +kernel
  · intro i hi st g e
    have h:=reference_at hi
    simpa only [referenceIndices,e,decide_eq_true_eq,rawCount] using h
  · intro i hi pd sh ht lvl cap e
    have h:=reference_at hi
    simp only [referenceIndices,e,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [rawCount]
    refine ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,?_⟩
    rintro ce co path rfl
    exact of_decide_eq_true h.2
theorem kfix_hdrOf6 (tr:Trace):Lvm6.Q.hdrOf6 tr=(bl (tr.getD 1 dflt).1).drop 32:=rfl
theorem signedHeader (ws:List Word) :
    Lvm6.Q.hdrOf6 (semanticTrace ws)=Lvm6.Q.hdrOf6 (physicalTrace ws):=by
  have h:toSigned 1=1:=by
    apply toSigned_outside
    intro o ho
    rw [opensConcrete] at ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide +kernel
  have hraw:1 < planP17.length:=by rw [rawCount]; decide
  have hs:1 < (physicalTrace ws).length:=by
    unfold physicalTrace
    rw [decode6_length,signedCount]
    decide
  have hc:1 < (semanticTrace ws).length:=by simpa [semanticTrace] using hraw
  have get (tr:Trace) (hi:1 < tr.length) :
      tr.getD 1 dflt=tr.getD 1 default:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [kfix_hdrOf6,kfix_hdrOf6]
  rw [get _ hc,get _ hs]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hraw,h]
  rfl
theorem signedChildHeader (vk c:Digest) (ws:List Word) :
    ChildHdr6 vk c (semanticTrace ws)↔ChildHdr6 vk c (physicalTrace ws):=by
  unfold ChildHdr6
  rw [signedHeader]
theorem nodeParentEarlier :
    ∀ i < signedPlan.length,∀ pd sh ht lvl cap,
      (signedPlan.getD i default).k = .node pd sh ht lvl cap→parentEntry opensTabP17 i < i:=by
  intro i hi pd sh ht lvl cap e
  obtain ⟨k,o,row,slot,h₀,h₁,h₂,h₃,h₄,ek,el,ep⟩ :=
    signedSites i hi (by rw [e]; rfl)
  have slotPos:slot≠0:=by
    rintro rfl
    rw [ek,openingKind,if_pos rfl] at e
    cases e
  exact (ep slotPos).1
theorem signedStreamSound {lay:Layout6} {ws:List Word} {ctx:Ctx} {M:Mem}
    (hQ:QOk6 signedPlan opensTabP17 lay) (hin:QIn6 signedPlan opensTabP17 lay ws M)
    (hProj:ProjectedLinks signedPlan lay opensTabP17 M)
    (hws:2 ^ lay.m≤ws.length) {N:Nat} (hinj:GInj N)
    (hN:ctx.cells .K≤N) (hNs:lay.sb + 2 ^ lay.m≤N) {pt:Ptr}
    (h:SegsHold ctx M pt (linkProgram signedPlan opensTabP17 lay pt).2)
    (hA:SegsAssert M pt (linkProgram signedPlan opensTabP17 lay pt).2) :
    let c:=Lvm.QSig.digAt M.k lay.cp
    (wordsBytes ws).take (hashedLen6 signedPlan)=tagTrace :: traceBytes (physicalTrace ws) ∧
    LinkOk6 planP17 c (semanticTrace ws) ∧
    PadOkB (wordsBytes ws) (hashedLen6 signedPlan):=by
  obtain ⟨lane,pad⟩:=linkProgram_lanes signedStream (by rw [signedCount]; decide) signedSites
    hQ hin hProj hws hinj hN hNs h hA
  have linked:=linkOkMapped_of_laneLinkMapped signedStream lane nodeParentEarlier
  exact ⟨stream_of_laneLinkMapped signedStream (by rw [signedCount]; decide) lane,
    canonical_linked signedScheduleMap linked,pad⟩
end Multiproof.SmallCaps
end

-- SmallCapsPow.lean
section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.Replay Lvm6 Lvm6.Q Multiproof.Plan
theorem powAddressesChecked:powAddressesAgree=true:=
  rawPlanChecks.2
theorem signedPowAddress {i st grind:Nat} (hi:i < planP17.length)
    (hk:(planP17.getD i default).k = .fs st grind) :
    toSigned i=i∧ansLane6 planP17 i=ansLane6 signedPlan i:=by
  have hs:i < signedPlan.length:=by rwa [signedCount,← rawCount]
  have offsets_len (p:List PE6) (acc:Nat):(offsL p acc).length=p.length+1:=by
    induction p generalizing acc with
    | nil => rfl
    | cons e es ih => simp [offsL,ih]
  have h₁:i < (offsL planP17 1).length:=by rw [offsets_len]; omega
  have h₂:i < (offsL signedPlan 1).length:=by rw [offsets_len]; omega
  have get:(planP17.zipIdx)[i]? = some (planP17.getD i default,i):=by
    rw [List.getElem?_zipIdx]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  let a:=(offsL planP17 1)[i]'h₁
  let b:=(offsL signedPlan 1)[i]'h₂
  have zipped:(List.zipWith powOffsets planP17.zipIdx
      ((offsL planP17 1).zip (offsL signedPlan 1)))[i]? =
      some (powOffsets (planP17.getD i default,i) (a,b)):=by
    rw [List.getElem?_zipWith,get]
    have hz:((offsL planP17 1).zip (offsL signedPlan 1))[i]? = some (a,b) :=
      List.getElem?_zip_eq_some.mpr ⟨by simp [a,List.getElem?_eq_getElem h₁],
        by simp [b,List.getElem?_eq_getElem h₂]⟩
    simp [hz]
  have hmem:=List.mem_of_getElem? zipped
  have check:=(List.all_eq_true.mp powAddressesChecked) _ hmem
  simp only [id,powOffsets,hk,decide_eq_true_eq] at check
  have sameEntry:=(signedSameEntry i hi).2
  rw [check.1] at sameEntry
  have ha:eLane6 planP17 i=eLane6 signedPlan i:=by
    rw [← eLaneF_eq,← eLaneF_eq]
    simp only [eLaneF,Nat.min_eq_left hi.le,Nat.min_eq_left hs.le,
      Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem h₂,Option.getD_some]
    exact congrArg (· / 8) check.2
  exact ⟨check.1,by simp only [ansLane6,ha,sameEntry]⟩
theorem signedAnswer (ws:List Word) {i:Nat} (hi:i < planP17.length) :
    aOf (semanticTrace ws) i=aOf (physicalTrace ws) (toSigned i):=by
  have hc:i < (semanticTrace ws).length:=by simpa [semanticTrace] using hi
  have hp:toSigned i < (physicalTrace ws).length:=by
    simpa only [physicalTrace,decode6_length] using (signedSameEntry i hi).1
  have get (tr:Trace) (j:Nat) (h:j < tr.length) :
      tr.getD j dflt=tr.getD j default:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  unfold aOf
  rw [get _ _ hc,get _ _ hp]
  unfold semanticTrace
  rw [toCanonical_at _ _ _ hi]
  rfl
end Multiproof.SmallCaps
end
