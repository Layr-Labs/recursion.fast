import SmallCapsPow
import Lvm6NodeSplitSim

-- SmallCapsEntryView.lean
section
set_option autoImplicit false
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm6 Lvm6.Q
open Lvm6.Node.Split
theorem entryAt_of_window {first second:List UInt8} {a b size:Nat}
    (fit₁:a + 40 + size≤first.length) (fit₂:b + 40 + size≤second.length)
    (same : ∀ j < 40 + size,first.getD (a+j) 0=second.getD (b+j) 0) :
    entryAt first a size=entryAt second b size:=by
  unfold entryAt
  apply Prod.ext
  all_goals dsimp only
  · apply congrArg (fun l:List UInt8 => (⟨l.toArray⟩:ByteArray))
    apply List.ext_getElem
    · simp only [List.length_take,List.length_drop]
      omega
    · intro j h₁ h₂
      have hj:j < size:=by simp only [List.length_take,List.length_drop] at h₁; omega
      rw [← List.getD_eq_getElem _ 0 h₁,← List.getD_eq_getElem _ 0 h₂,
        getD_take_drop _ _ _ _ hj,getD_take_drop _ _ _ _ hj]
      simpa only [Nat.add_assoc] using same (8+j) (by omega)
  · apply Vector.ext
    intro j hj
    simp only [Vector.getElem_ofFn]
    simpa only [Nat.add_assoc] using same (8+size+j) (by omega)
theorem entryWords_eq {raw signed:List Word} {a b n off size:Nat}
    (fit:off + 40 + size≤8*n)
    (rawFit:a+n≤raw.length) (signedFit:b+n≤signed.length)
    (same : ∀ j < n,raw.getD (a+j) 0=signed.getD (b+j) 0) :
    entryAt (wordsBytes raw) (8*a+off) size=entryAt (wordsBytes signed) (8*b+off) size:=by
  apply entryAt_of_window
  · rw [wordsBytes_length]
    omega
  · rw [wordsBytes_length]
    omega
  · intro j hj
    have hq:(off+j)/8 < n:=by omega
    have hr:(off+j)%8 < 8:=Nat.mod_lt _ (by decide)
    have ha:a+(off+j)/8 < raw.length:=by omega
    have hb:b+(off+j)/8 < signed.length:=by omega
    rw [show 8*a+off+j=8*(a+(off+j)/8)+(off+j)%8 by omega,
      show 8*b+off+j=8*(b+(off+j)/8)+(off+j)%8 by omega,
      wordsBytes_getD ha hr,wordsBytes_getD hb hr,same _ hq]
theorem canonicalEntries {raw physical:List Word}
    (agree : ∀ i < planP17.length,
      entryAt (wordsBytes raw) (bOff6 planP17 i) (planP17.getD i default).len =
      entryAt (wordsBytes physical) (bOff6 signedPlan (toSigned i))
        (signedPlan.getD (toSigned i) default).len) :
    decode6 planP17 raw=semanticTrace physical:=by
  apply List.ext_getElem
  · simp [decode6_length,semanticTrace,Multiproof.Plan.toCanonical_length]
  · intro i hraw hsem
    have hi:i < planP17.length:=by simpa only [decode6_length] using hraw
    have hp:toSigned i < signedPlan.length:=(signedSameEntry i hi).1
    have hphysical:toSigned i < (physicalTrace physical).length:=by
      simpa only [physicalTrace,decode6_length] using hp
    rw [← List.getD_eq_getElem _ dflt hraw,decode6_getD _ _ hi,agree _ hi,
      ← decode6_getD _ _ hp,← List.getD_eq_getElem _ default hsem]
    change (decode6 signedPlan physical).getD (toSigned i) dflt =
      (Multiproof.Plan.toCanonical planP17.length toSigned (physicalTrace physical)).getD i default
    rw [Multiproof.Plan.toCanonical_at _ _ _ hi]
    change (physicalTrace physical).getD (toSigned i) dflt=_
    rw [List.getD_eq_getElem _ _ hphysical,List.getD_eq_getElem _ _ hphysical]
end Multiproof.SmallCaps
end

-- SmallCapsWordMap.lean
section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace Multiproof.SmallCaps
open RecursionFast Lvm Lvm6 Lvm6.Q Multiproof.Plan
def rowStride (o:Open6Q):Nat:=5 + o.row / 8 + 13 * o.path
def rawStart (base:Nat) (o:Open6Q) (row slot:Nat):Nat :=
  base + row * rowStride o + if slot=0 then 0 else 5 + o.row / 8 + 13 * (slot - 1)
def checkRawLanes (p:List PE6) (o:Open6Q):Bool :=
  let offsets:=(offsL p 1).map (· / 8)
  let base:=offsets.getD o.i0 0
  let actual:=(offsets.drop o.i0).take (openWidths o)
  let expected:=(List.range (openWidths o)).map fun n =>
    rawStart base o (n / (1+o.path)) (n % (1+o.path))
  actual == expected
def outsideOpenings (i:Nat):Bool := !(decide (inside o0 i) || decide (inside o1 i) || decide (inside o2 i))
def outsideOffset (n:Nat × Nat × Nat):Bool :=
  !outsideOpenings n.1 || n.2.1 == n.2.2
noncomputable def outsideOffsetsAgree:Bool :=
  (List.zipWith (fun n pair => (n,pair)) (List.range (planP17.length+1))
    ((offsL planP17 1).zip (offsL signedPlan 1))).all outsideOffset
def groupBase (o:Open6Q):Nat :=
  if o.i0=992 then 16668 else if o.i0=2207 then 33825 else 44875
private def openingLayout (o:Open6Q) : Prop :=
  (eLane6F planP17 o.i0=groupBase o ∧ eLane6F signedPlan o.i0=groupBase o) ∧
  eLane6F planP17 (o.i0 + width o)=groupBase o + o.t*rowStride o
private theorem check_offset_fast (i u v : Nat) :
    outsideOffset (i,u,v) =
      ((u == v) ||
        ((Nat.ble o0.i0 i && Nat.blt i (o0.i0 + width o0)) ||
         (Nat.ble o1.i0 i && Nat.blt i (o1.i0 + width o1)) ||
         (Nat.ble o2.i0 i && Nat.blt i (o2.i0 + width o2)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [outsideOffset,outsideOpenings,Bool.not_not,Bool.or_eq_true,Bool.and_eq_true,
    Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq,inside]
  exact or_comm
private theorem offsets_length (P:List PE6) (start:Nat) :
    (offsL P start).length=P.length + 1:=by
  induction P generalizing start with
  | nil => rfl
  | cons a rest ih => simp [offsL,ih]
private theorem check_all_offsets {xs ys : List PE6} (h : xs.length = ys.length)
    (check : Nat → Nat → Nat → Bool) (i a b : Nat) :
    (List.zipWith (fun n pair => (n,pair)) (List.range' i (xs.length+1))
      ((offsL xs a).zip (offsL ys b))).all
        (fun t => outsideOffset t && check t.1 (t.2.1 / 8) (t.2.2 / 8)) =
    let test := fun (j u v : Nat) =>
      (((u == v) ||
        ((Nat.ble o0.i0 j && Nat.blt j (o0.i0 + width o0)) ||
         (Nat.ble o1.i0 j && Nat.blt j (o1.i0 + width o1)) ||
         (Nat.ble o2.i0 j && Nat.blt j (o2.i0 + width o2)))) && check j (Nat.div u 8) (Nat.div v 8))
    List.rec (motive := fun _ => List PE6 → Nat → Nat → Nat → Bool)
      (fun _ => test)
      (fun x _ next zs j u v => List.casesOn (motive := fun _ => Bool) zs false
        (fun z rest => test j u v &&
          next rest (Nat.add j 1) (Nat.add (Nat.add u 40) x.len)
            (Nat.add (Nat.add v 40) z.len))) xs ys i a b := by
  induction xs generalizing ys i a b with
  | nil =>
    cases ys with
    | nil =>
      change ((outsideOffset (i,a,b) && check i (a/8) (b/8)) && true) = _
      rw [Bool.and_true,check_offset_fast] <;> rfl
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have ht : xs.length = ys.length := Nat.succ.inj h
      rw [List.length_cons,List.range'_succ,offsL,offsL,List.zip_cons_cons,
        List.zipWith_cons_cons,List.all_cons,check_offset_fast,ih ht] <;> rfl

private theorem offsets_and_checks {P Q : List PE6} (len:P.length=Q.length)
    (check : Nat → Nat → Nat → Bool)
    (h:(List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1))).all
        (fun t => outsideOffset t && check t.1 (t.2.1 / 8) (t.2.2 / 8))=true) :
    (List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1))).all outsideOffset=true ∧
    ∀ i ≤ P.length,check i (eLane6 P i) (eLane6 Q i)=true := by
  refine ⟨List.all_eq_true.mpr (fun t ht => (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h t ht)).1),?_⟩
  intro i hi
  have hs:i≤Q.length:=by rwa [← len]
  have h₁:i < (offsL P 1).length:=by rw [offsets_length]; exact Nat.lt_succ_of_le hi
  have h₂:i < (offsL Q 1).length:=by rw [offsets_length]; exact Nat.lt_succ_of_le hs
  let a:=(offsL P 1)[i]'h₁
  let b:=(offsL Q 1)[i]'h₂
  have get:(List.range (P.length+1))[i]? = some i:=List.getElem?_range (Nat.lt_succ_of_le hi)
  have hz:((offsL P 1).zip (offsL Q 1))[i]? = some (a,b) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂⟩
  have zipped:(List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1)))[i]? = some (i,a,b):=by
    rw [List.getElem?_zipWith,get,hz]
  have value:= (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ (List.mem_of_getElem? zipped))).2
  have getOff (p:List PE6) (hp:i≤p.length) :
      (offsL p 1).getD i 0=bOff6 p i:=by
    have e:=offsL_getD p 1 i
    rwa [Nat.min_eq_left hp] at e
  rw [eLane6,eLane6,← getOff _ hi,← getOff _ hs,List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂]
  exact value

private theorem offset_segment (P Q:List PE6) (o:Open6Q)
    (bound:o.i0+width o≤P.length)
    (h:∀ i ≤ P.length, (fun (o:Open6Q) (i u v:Nat) =>
      !(Nat.ble o.i0 i && Nat.ble i (o.i0 + width o)) ||
        ((u == rawStart (groupBase o) o ((i-o.i0) / (1+o.path)) ((i-o.i0) % (1+o.path))) &&
         (!(i == o.i0) || v == groupBase o))) o i (eLane6 P i) (eLane6 Q i)=true) :
    checkRawLanes P o=true ∧
    (eLane6F P o.i0=groupBase o ∧ eLane6F Q o.i0=groupBase o) ∧
    eLane6F P (o.i0+width o)=groupBase o + o.t*rowStride o := by
  have head:=Nat.le_trans (Nat.le_add_right o.i0 _) bound
  have here (j:Nat) (hj:j≤width o) :
      eLane6 P (o.i0+j)=rawStart (groupBase o) o (j / (1+o.path)) (j % (1+o.path)) ∧
      (j=0 → eLane6 Q (o.i0+j)=groupBase o) := by
    have lo:o.i0≤o.i0+j:=Nat.le_add_right _ _
    have hi:o.i0+j≤o.i0+width o:=Nat.add_le_add_left hj _
    have step:=h _ (Nat.le_trans hi bound)
    simp only [Nat.ble_eq.mpr lo,Nat.ble_eq.mpr hi,Bool.and_true,Bool.not_true,Bool.false_or,
      Bool.and_eq_true,Nat.add_sub_cancel_left,beq_iff_eq] at step
    refine ⟨step.1,?_⟩
    intro eq
    subst j
    simpa using step.2
  have starts:eLane6 P o.i0=groupBase o ∧ eLane6 Q o.i0=groupBase o:=by
    obtain ⟨left,right⟩:=here 0 (Nat.zero_le _)
    exact ⟨by simpa [rawStart] using left,right rfl⟩
  simp only [← eLane6_eq_F]
  refine ⟨?_,starts,?_⟩
  · let offsets:=(offsL P 1).map (· / 8)
    have read (i:Nat) (hi:i≤P.length):offsets.getD i 0=eLane6 P i:=by
      have h1:i < (offsL P 1).length:=by rw [offsets_length];exact Nat.lt_succ_of_le hi
      have h2:i < offsets.length:=by simpa [offsets] using h1
      have eq:=offsL_getD P 1 i
      rw [Nat.min_eq_left hi] at eq
      rw [List.getD_eq_getElem offsets 0 h2,show offsets[i]=((offsL P 1)[i] / 8) from List.getElem_map _,
        ← List.getD_eq_getElem (offsL P 1) 0 h1,eq]
      rfl
    apply beq_iff_eq.mpr
    change (offsets.drop o.i0).take (openWidths o) =
      (List.range (openWidths o)).map (fun i => rawStart (offsets.getD o.i0 0) o
        (i / (1+o.path)) (i % (1+o.path)))
    apply List.ext_getElem
    · simp only [offsets,List.length_take,List.length_drop,List.length_map,List.length_range,offsets_length]
      change min (width o) (P.length + 1 - o.i0) = width o
      exact min_eq_left (by omega)
    · intro j h₁ h₂
      have hj:j<openWidths o:=by simpa using h₂
      rw [← List.getD_eq_getElem _ 0 h₁,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hj,
        List.getElem?_drop,← List.getD_eq_getElem?_getD,List.getElem_map,List.getElem_range,
        read o.i0 head,starts.1,read (o.i0+j) (Nat.le_trans (Nat.add_le_add_left hj.le _) bound)]
      exact (here j hj.le).1
  · have p:0<1+o.path:=Nat.add_pos_left (Nat.zero_lt_succ _) _
    simpa [rawStart,width,Nat.mul_div_cancel_left _ p,Nat.mul_mod_right] using (here (width o) le_rfl).1

private theorem geometry_test (P Q:List PE6) (hp:P.length=3340) (hq:Q.length=3340)
    (h:
    let segment:=fun (o:Open6Q) (i u v:Nat) =>
      !(Nat.ble o.i0 i && Nat.ble i (o.i0 + width o)) ||
        ((Nat.beq u (let j:=Nat.sub i o.i0; let n:=Nat.add 1 o.path; let head:=Nat.add 5 (Nat.div o.row 8);
                    let col:=Nat.mod j n; Nat.add (Nat.add (groupBase o) (Nat.mul (Nat.div j n) (Nat.add head (Nat.mul 13 o.path))))
                        (if col=0 then 0 else Nat.add head (Nat.mul 13 (Nat.sub col 1))))) &&
         (!(Nat.beq i o.i0) || Nat.beq v (groupBase o)))
    let check := fun i u v =>
      segment o0 i u v && segment o1 i u v && segment o2 i u v
    let test := fun (j u v : Nat) =>
      (((u == v) ||
        ((Nat.ble o0.i0 j && Nat.blt j (o0.i0 + width o0)) ||
         (Nat.ble o1.i0 j && Nat.blt j (o1.i0 + width o1)) ||
         (Nat.ble o2.i0 j && Nat.blt j (o2.i0 + width o2)))) && check j (Nat.div u 8) (Nat.div v 8))
    List.rec (motive := fun _ => List PE6 → Nat → Nat → Nat → Bool)
      (fun _ => test)
      (fun x _ next zs j u v => List.casesOn (motive := fun _ => Bool) zs false
        (fun z rest => test j u v &&
          next rest (Nat.add j 1) (Nat.add (Nat.add u 40) x.len)
            (Nat.add (Nat.add v 40) z.len))) P Q 0 1 1=true) :
    opensTabP17.all (checkRawLanes P)=true ∧
    (List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1))).all outsideOffset=true ∧
    ∀ o∈opensTabP17, (eLane6F P o.i0=groupBase o ∧ eLane6F Q o.i0=groupBase o) ∧
      eLane6F P (o.i0 + width o)=groupBase o + o.t*rowStride o := by
  let segment:=fun (o:Open6Q) (i u v:Nat) =>
      !(Nat.ble o.i0 i && Nat.ble i (o.i0 + width o)) ||
        ((Nat.beq u (let j:=Nat.sub i o.i0; let n:=Nat.add 1 o.path; let head:=Nat.add 5 (Nat.div o.row 8);
                    let col:=Nat.mod j n; Nat.add (Nat.add (groupBase o) (Nat.mul (Nat.div j n) (Nat.add head (Nat.mul 13 o.path))))
                        (if col=0 then 0 else Nat.add head (Nat.mul 13 (Nat.sub col 1))))) &&
         (!(Nat.beq i o.i0) || Nat.beq v (groupBase o)))
  let check:=fun (i u v:Nat) => segment o0 i u v && segment o1 i u v && segment o2 i u v
  have len:=hp.trans hq.symm
  have eq:=check_all_offsets len check 0 1 1
  rw [← List.range_eq_range'] at eq
  obtain ⟨outside,lookup⟩:=offsets_and_checks len check (eq.trans h)
  have each (o:Open6Q) (ho:o∈opensTabP17) (i:Nat) (hi:i≤P.length) :
      segment o i (eLane6 P i) (eLane6 Q i)=true := by
    have value:=lookup i hi
    simp only [check,Bool.and_eq_true] at value
    simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl|rfl
    · exact value.1.1
    · exact value.1.2
    · exact value.2
  have ok (o:Open6Q) (ho:o∈opensTabP17) :=
    offset_segment P Q o (by
      rw [hp]
      simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl|rfl|rfl <;> decide) (each o ho)
  exact ⟨List.all_eq_true.mpr (fun o ho => (ok o ho).1),outside,fun o ho => (ok o ho).2⟩

private theorem layoutChecks :
    opensTabP17.all (checkRawLanes planP17)=true ∧ outsideOffsetsAgree=true ∧
    openingLayout o0 ∧ openingLayout o1 ∧ openingLayout o2:=by
  obtain ⟨raw,outside,layout⟩:=geometry_test planP17 signedPlan rawCount signedCount (by decide +kernel)
  exact ⟨raw,outside,layout o0 (by decide),layout o1 (by decide),layout o2 (by decide)⟩
theorem rawLanesChecked:opensTabP17.all (checkRawLanes planP17)=true:=layoutChecks.1
theorem outsideOffsetsChecked:outsideOffsetsAgree=true:=layoutChecks.2.1
private theorem layoutAt {o:Open6Q} (ho:o∈opensTabP17) : openingLayout o:=by
  simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact layoutChecks.2.2.1
  · exact layoutChecks.2.2.2.1
  · exact layoutChecks.2.2.2.2
theorem checkRawLanes_at {P:List PE6} {o:Open6Q} (check:checkRawLanes P o=true)
    {row slot:Nat} (hr:row < o.t) (hs:slot≤o.path)
    (head:o.i0≤P.length) (here:o.i0 + Geometry.rowIndex (1+o.path) row slot≤P.length) :
    eLane6 P (o.i0 + Geometry.rowIndex (1+o.path) row slot)=rawStart (eLane6 P o.i0) o row slot:=by
  let offsets:=(offsL P 1).map (· / 8)
  have hmatch:=beq_iff_eq.mp check
  change (offsets.drop o.i0).take (openWidths o) =
    (List.range (openWidths o)).map (fun i => rawStart (offsets.getD o.i0 0) o (i / (1+o.path)) (i % (1+o.path))) at hmatch
  have read (i:Nat) (h:i≤P.length):offsets.getD i 0=eLane6 P i:=by
    have h1:i < (offsL P 1).length:=by rw [offsets_length]; omega
    have h2:i < offsets.length:=by simpa [offsets] using h1
    have eq:=offsL_getD P 1 i
    rw [Nat.min_eq_left h] at eq
    rw [List.getD_eq_getElem offsets 0 h2,show offsets[i]=((offsL P 1)[i] / 8) from List.getElem_map _,
      ← List.getD_eq_getElem (offsL P 1) 0 h1,eq]
    rfl
  let index:=Geometry.rowIndex (1+o.path) row slot
  have good:index < openWidths o:=by
    unfold index Geometry.rowIndex openWidths
    rw [Nat.mul_comm (1+o.path) o.t]
    have hh:=Nat.mul_le_mul_right (1 + o.path) (show row+1≤o.t by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  have result:=congrArg (fun arr:List Nat => arr.getD index 0) hmatch
  have a:(offsets.drop o.i0 |>.take (openWidths o)).getD index 0=offsets.getD (o.i0 + index) 0:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos good,List.getElem?_drop,← List.getD_eq_getElem?_getD]
  have rhs:((List.range (openWidths o)).map fun i => rawStart (offsets.getD o.i0 0) o (i / (1+o.path)) (i % (1+o.path))).getD index 0 =
      rawStart (offsets.getD o.i0 0) o row slot:=by
    rw [List.getD_eq_getElem _ _ (by simpa using good),List.getElem_map,List.getElem_range]
    have hpos:0 < 1 + o.path:=by omega
    have hs':slot < 1 + o.path:=by omega
    simp [index,Geometry.rowIndex,Nat.mul_comm row (1+o.path),Nat.mul_add_div hpos,
      Nat.add_mod,Nat.mod_eq_of_lt hs',Nat.div_eq_of_lt hs']
  rw [a,rhs,read o.i0 head,read (o.i0 + index) here] at result
  exact result
private theorem offsets_at {P Q : List PE6} {i : Nat} (hi : i ≤ P.length)
    (hs : i ≤ Q.length) (outside : ∀ o ∈ opensTabP17, ¬inside o i)
    (check : (List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1))).all outsideOffset = true) :
    bOff6 P i = bOff6 Q i := by
  have h₁:i < (offsL P 1).length:=by rw [offsets_length]; exact Nat.lt_succ_of_le hi
  have h₂:i < (offsL Q 1).length:=by rw [offsets_length]; exact Nat.lt_succ_of_le hs
  let a:=(offsL P 1)[i]'h₁
  let b:=(offsL Q 1)[i]'h₂
  have get:(List.range (P.length+1))[i]? = some i:=List.getElem?_range (Nat.lt_succ_of_le hi)
  have hz:((offsL P 1).zip (offsL Q 1))[i]? = some (a,b) :=
    List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂⟩
  have zipped:(List.zipWith (fun n pair => (n,pair)) (List.range (P.length+1))
      ((offsL P 1).zip (offsL Q 1)))[i]? = some (i,a,b):=by
    rw [List.getElem?_zipWith,get,hz]
  have checked:=List.all_eq_true.mp check _ (List.mem_of_getElem? zipped)
  simp only [opensConcrete] at outside
  have h0 : ¬inside o0 i:=outside o0 (by simp)
  have h1 : ¬inside o1 i:=outside o1 (by simp)
  have h2 : ¬inside o2 i:=outside o2 (by simp)
  simp [outsideOffset,outsideOpenings,h0,h1,h2] at checked
  have getOff (p:List PE6) (hp:i≤p.length) :
      (offsL p 1).getD i 0=bOff6 p i:=by
    have e:=offsL_getD p 1 i
    rwa [Nat.min_eq_left hp] at e
  rw [← getOff _ hi,← getOff _ hs,List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂]
  exact checked
theorem outsideOffset_agree {i:Nat} (hi:i≤planP17.length)
    (outside : ∀ o∈opensTabP17,¬inside o i) :
    bOff6 planP17 i=bOff6 signedPlan i:=by
  exact offsets_at (Q := signedPlan) hi (by rwa [signedCount,← rawCount]) outside outsideOffsetsChecked
theorem groupBase_correct {o:Open6Q} (ho:o∈opensTabP17) :
    eLane6 planP17 o.i0=groupBase o∧eLane6 signedPlan o.i0=groupBase o:=by
  rw [eLane6_eq_F,eLane6_eq_F]
  exact (layoutAt ho).1
def mapGroupWord (o:Open6Q) (j:Nat):Nat :=
  let base:=groupBase o
  let r:=(j-base)/rowStride o
  let slot:=(j-base)%rowStride o
  let head:=5+o.row/8
  if slot < head then base+r*head+slot
  else
    let level:=(slot-head)/13
    let word:=(slot-head)%13
    base+o.t*head+(level*o.t+r)*13+word
def groupContains (o:Open6Q) (j:Nat):Prop :=
  groupBase o≤j∧j < groupBase o + o.t*rowStride o
instance groupContainsDec (o:Open6Q) (j:Nat):Decidable (groupContains o j):=by
  unfold groupContains
  infer_instance
def physicalWord (j:Nat):Nat :=
  if groupContains o0 j then mapGroupWord o0 j
  else if groupContains o1 j then mapGroupWord o1 j
  else if groupContains o2 j then mapGroupWord o2 j
  else j
theorem physicalWord_at {o:Open6Q} (ho:o∈opensTabP17) {j:Nat}
    (h:groupContains o j):physicalWord j=mapGroupWord o j:=by
  simp only [opensConcrete,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · simp [physicalWord,h]
  · have h0 : ¬groupContains o0 j:=by
      unfold groupContains o1 groupBase rowStride at h
      unfold groupContains o0 groupBase rowStride
      norm_num at h ⊢
      omega
    simp [physicalWord,h0,h]
  · have h0 : ¬groupContains o0 j:=by
      unfold groupContains o2 groupBase rowStride at h
      unfold groupContains o0 groupBase rowStride
      norm_num at h ⊢
      omega
    have h1 : ¬groupContains o1 j:=by
      unfold groupContains o2 groupBase rowStride at h
      unfold groupContains o1 groupBase rowStride
      norm_num at h ⊢
      omega
    simp [physicalWord,h0,h1,h]
theorem rowWordBound (o:Open6Q) {row intra:Nat}
    (hr:row < o.t) (hi:intra < rowStride o) :
    groupContains o (groupBase o + row*rowStride o + intra):=by
  unfold groupContains
  have e:=Nat.mul_le_mul_right (rowStride o) (show row+1≤o.t by omega)
  rw [Nat.add_mul,Nat.one_mul] at e
  omega
theorem groupWord_leaf {o:Open6Q} (ho:o∈opensTabP17) {row j:Nat} (hr:row < o.t)
    (hj:j < 5 + o.row/8) :
    physicalWord (rawStart (groupBase o) o row 0+j) =
      entryStart (groupBase o) o row 0+j:=by
  let width:=rowStride o
  have hwidth:0 < width:=by unfold width rowStride; omega
  have hi:j < width:=by unfold width rowStride; omega
  have lhs:rawStart (groupBase o) o row 0+j=groupBase o + row*width + j:=by
    simp [rawStart,width]
  rw [lhs,physicalWord_at ho (rowWordBound o hr hi)]
  have shift:groupBase o+row*width+j-groupBase o=row*width+j:=by omega
  have hd:(row*width+j)/width=row:=by
    rw [Nat.mul_comm row width,Nat.mul_add_div hwidth,Nat.div_eq_of_lt hi,Nat.add_zero]
  have hm:(row*width+j)%width=j:=by
    rw [Nat.mul_comm row width,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  unfold mapGroupWord
  dsimp only
  change (if (groupBase o+row*width+j-groupBase o)%width < 5+o.row/8 then _ else _)=_
  rw [shift,hd,hm,if_pos hj]
  rfl
theorem groupWord_node {o:Open6Q} (ho:o∈opensTabP17) {row level j:Nat}
    (hr:row < o.t) (hl:level < o.path) (hj:j < 13) :
    physicalWord (rawStart (groupBase o) o row (level+1)+j) =
      entryStart (groupBase o) o row (level+1)+j:=by
  let width:=rowStride o
  let head:=5 + o.row/8
  let intra:=head + level*13+j
  have hwidth:0 < width:=by unfold width rowStride; omega
  have hi:intra < width:=by unfold intra head width rowStride; omega
  have lhs:rawStart (groupBase o) o row (level+1)+j=groupBase o + row*width + intra:=by
    simp [rawStart,width,head,intra,Nat.add_assoc,Nat.mul_comm]
  rw [lhs,physicalWord_at ho (rowWordBound o hr hi)]
  have shift:groupBase o+row*width+intra-groupBase o=row*width+intra:=by omega
  have hd:(row*width+intra)/width=row:=by
    rw [Nat.mul_comm row width,Nat.mul_add_div hwidth,Nat.div_eq_of_lt hi,Nat.add_zero]
  have hm:(row*width+intra)%width=intra:=by
    rw [Nat.mul_comm row width,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  have lower : ¬intra < head:=by unfold intra; omega
  have inner:intra-head=level*13+j:=by unfold intra; omega
  have lvl:(level*13+j)/13=level:=by
    rw [Nat.mul_comm level 13,Nat.mul_add_div (by decide),Nat.div_eq_of_lt hj,Nat.add_zero]
  have word:(level*13+j)%13=j:=by
    rw [Nat.mul_comm level 13,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  unfold mapGroupWord
  dsimp only
  change (if (groupBase o+row*width+intra-groupBase o)%width < head then _ else _)=_
  rw [shift,hd,hm,if_neg lower,inner,lvl,word]
  simp [entryStart,Geometry.layerWord,Nat.add_assoc]
def wordsAt (p:List PE6) (i:Nat):Nat :=
  if i=0 then 6 else 5 + (p.getD i default).len / 8
theorem rawGroupEnd {o:Open6Q} (ho:o∈opensTabP17) :
    eLane6 planP17 (o.i0 + width o)=groupBase o + o.t*rowStride o:=by
  rw [eLane6_eq_F]
  exact (layoutAt ho).2
theorem rawStream:streamOkL6 planP17=true:=by
  rw [← planOf_P17_eq]
  exact streamOkP17
theorem rawWordsAt_succ {i:Nat} (hi:i < planP17.length) :
    eLane6 planP17 (i+1)=eLane6 planP17 i + wordsAt planP17 i:=by
  by_cases eq:i=0
  · subst i
    decide +kernel
  · rw [eLane6_succ rawStream (by omega) hi,wordsAt,if_neg eq]
    omega
theorem word_outside_group {i j:Nat} (hi:i < planP17.length)
    (bound:j < wordsAt planP17 i) {o:Open6Q} (ho:o∈opensTabP17)
    (outside : ¬inside o i) : ¬groupContains o (eLane6 planP17 i+j):=by
  unfold inside at outside
  unfold groupContains
  have bounds:=List.all_eq_true.mp opening_bounds o ho
  simp only [decide_eq_true_eq,signedCount] at bounds
  have endpoint:o.i0 + width o≤planP17.length:=by
    rw [rawCount]
    exact bounds.2
  by_cases early:i < o.i0
  · have hb:=bOff6_mono planP17 (i:=i+1) (j:=o.i0) (by omega) (by omega)
    have he:=Nat.div_le_div_right (c:=8) hb
    change eLane6 planP17 (i+1)≤eLane6 planP17 o.i0 at he
    rw [rawWordsAt_succ hi,(groupBase_correct ho).1] at he
    omega
  · have late:o.i0 + width o≤ i:=by omega
    have hb:=bOff6_mono planP17 (i:=o.i0+width o) (j:=i) late hi.le
    have he:=Nat.div_le_div_right (c:=8) hb
    change eLane6 planP17 (o.i0+width o)≤eLane6 planP17 i at he
    rw [rawGroupEnd ho] at he
    omega
theorem physicalWord_unchanged {i j:Nat} (hi:i < planP17.length)
    (bound:j < wordsAt planP17 i) (outside : ∀ o∈opensTabP17,¬ inside o i) :
    physicalWord (eLane6 planP17 i+j)=eLane6 signedPlan (toSigned i)+j:=by
  have ha:=word_outside_group hi bound (o:=o0) (by simp [opensConcrete]) (outside _ (by simp [opensConcrete]))
  have hb:=word_outside_group hi bound (o:=o1) (by simp [opensConcrete]) (outside _ (by simp [opensConcrete]))
  have hc:=word_outside_group hi bound (o:=o2) (by simp [opensConcrete]) (outside _ (by simp [opensConcrete]))
  rw [toSigned_outside outside]
  have eq:eLane6 planP17 i=eLane6 signedPlan i :=
    congrArg (fun k => k/8) (outsideOffset_agree hi.le outside)
  rw [← eq]
  simp [physicalWord,ha,hb,hc]
theorem physicalWord_matches {i j:Nat} (hi:i < planP17.length)
    (hj:j < wordsAt planP17 i) :
    physicalWord (eLane6 planP17 i+j)=eLane6 signedPlan (toSigned i)+j:=by
  by_cases opened : ∃ o∈opensTabP17,inside o i
  · obtain ⟨o,ho,therein⟩:=opened
    obtain ⟨row,slot,hr,hs,eq⟩:=rowCoordinates therein
    have lim:1≤o.i0∧o.i0 + openWidths o≤signedPlan.length :=
      of_decide_eq_true (List.all_eq_true.mp opening_bounds o ho)
    have boundRaw:o.i0≤planP17.length:=by
      rw [rawCount]
      rw [signedCount] at lim
      omega
    have hLayout:=List.all_eq_true.mp rawLanesChecked o ho
    have lane:=checkRawLanes_at hLayout hr hs boundRaw (by omega:o.i0 + Geometry.rowIndex (1+o.path) row slot≤planP17.length)
    have hPhys:=List.all_eq_true.mp lanesChecked o ho
    have address:=(signedSameEntry i hi).1
    rw [eq,toSigned_at ho hr hs] at address
    have signedLane:=checkLanes_at hPhys hr hs (by omega) address.le
    rw [(groupBase_correct ho).1] at lane
    rw [(groupBase_correct ho).2] at signedLane
    have idxNeg:i≠0:=by omega
    have within:row*(1+o.path)+slot < o.t*(1+o.path):=by
      have m:=Nat.mul_le_mul_right (1+o.path) (show row+1≤o.t by omega)
      rw [Nat.add_mul,Nat.one_mul] at m
      omega
    have kind:=opensOK_at rawOpenOK ho within
    rw [o.plan_getD hr (by omega)] at kind
    have atIdx:(planP17.getD i default).len =
        if slot=0 then o.row else 64:=by
      rw [eq,Geometry.rowIndex,kind]
      split <;> rfl
    rw [wordsAt,if_neg idxNeg,atIdx] at hj
    rw [eq,toSigned_at ho hr hs,lane,signedLane]
    cases slot with
    | zero => exact groupWord_leaf ho hr (by simpa using hj)
    | succ level =>
      exact groupWord_node ho hr (by omega) (by simpa using hj)
  · exact physicalWord_unchanged hi hj (fun o ho bad => opened ⟨o,ho,bad⟩)
def canonicalWords (ws:List Word):List Word :=
  let input:=ws.toArray
  (List.range ws.length).map fun j => input.getD (physicalWord j) 0
@[simp] theorem canonicalWords_length (ws:List Word) :
    (canonicalWords ws).length=ws.length:=by simp [canonicalWords]
theorem canonicalWords_at (ws:List Word) {i:Nat} (hi:i < ws.length) :
    (canonicalWords ws).getD i 0=ws.getD (physicalWord i) 0:=by
  simp only [canonicalWords,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.getD_some,Array.getD_eq_getD_getElem?,List.getElem?_toArray]
theorem entry_window {p:List PE6} (stream:streamOkL6 p=true)
    {i:Nat} (hi:i < p.length) :
    let off:=if i=0 then 1 else 0
    bOff6 p i=8*eLane6 p i+off ∧
    off+40+(p.getD i default).len=8*wordsAt p i:=by
  dsimp only
  by_cases zero:i=0
  · subst i
    rw [wordsAt,if_pos rfl]
    simp only [if_pos rfl,bOff6,eLane6,List.take_zero,Lvm.QLink.slenS,List.map_nil,List.sum_nil,Nat.add_zero]
    have first:=(plan0 stream hi).1
    change (p[0]?.getD default).len=7 at first
    norm_num [first]
  · rw [if_neg zero,wordsAt,if_neg zero,Nat.add_zero,Nat.zero_add,
      bOff6_eq stream (by omega) hi.le]
    have multiple:=streamOk6_len stream (i:=i) (by omega) hi
    omega
theorem canonicalWords_decode (ws:List Word) (size:hashedLen6 signedPlan≤8*ws.length)
    (rawSize:hashedLen6 planP17≤8*ws.length) :
    decode6 planP17 (canonicalWords ws)=semanticTrace ws:=by
  apply canonicalEntries
  intro i hi
  have address:=signedSameEntry i hi
  have eqZero:toSigned i=0↔i=0:=by
    constructor
    · intro z
      by_contra neg
      by_cases opened : ∃ o∈opensTabP17,inside o i
      · obtain ⟨o,ho,b⟩:=opened
        obtain ⟨row,slot,hr,hs,ei⟩:=rowCoordinates b
        have start:=(of_decide_eq_true (List.all_eq_true.mp opening_bounds o ho) :
          1≤o.i0∧o.i0 + openWidths o≤signedPlan.length).1
        rw [ei,toSigned_at ho hr hs] at z
        omega
      · rw [toSigned_outside (fun o ho b => opened ⟨o,ho,b⟩)] at z
        exact neg z
    · rintro rfl
      exact signedScheduleMap.zero
  obtain ⟨baseRaw,spanRaw⟩:=entry_window rawStream hi
  obtain ⟨baseSigned,spanSigned⟩:=entry_window signedStream address.1
  simp only [eqZero,address.2] at baseSigned spanSigned
  have lenEq:wordsAt signedPlan (toSigned i)=wordsAt planP17 i:=by omega
  rw [baseRaw,baseSigned,address.2]
  have fitRaw:=hB6 (ws:=ws) rawSize hi
  have fitSigned:=hB6 (ws:=ws) size address.1
  rw [wordsBytes_length,baseRaw] at fitRaw
  rw [wordsBytes_length,baseSigned,address.2] at fitSigned
  apply entryWords_eq (n:=wordsAt planP17 i) (by omega)
  · simp only [canonicalWords_length]
    omega
  · omega
  · intro j hj
    rw [canonicalWords_at _ (by omega),physicalWord_matches hi hj]
theorem physicalWord_bounds {size j:Nat} (stream:51352≤size) (hj:j < size) :
    physicalWord j < size:=by
  unfold physicalWord
  split_ifs with h0 h1 h2
  · unfold groupContains groupBase rowStride o0 at h0
    norm_num at h0
    unfold mapGroupWord groupBase rowStride o0
    norm_num
    split_ifs <;> omega
  · unfold groupContains groupBase rowStride o1 at h1
    norm_num at h1
    unfold mapGroupWord groupBase rowStride o1
    norm_num
    split_ifs <;> omega
  · unfold groupContains groupBase rowStride o2 at h2
    norm_num at h2
    unfold mapGroupWord groupBase rowStride o2
    norm_num
    split_ifs <;> omega
  · exact hj
def logicalMem (M:Lvm.Loop.Mem):Lvm.Loop.Mem :=
  { M with k:=fun j => M.k (physicalWord j) }
theorem logicalMem_view {M:Lvm.Loop.Mem} {ws:List Word}
    (h : ∀ j < ws.length,M.k j=Lvm.QLink.laneK ws j) (enough:51352≤ws.length) :
    ∀ j < (canonicalWords ws).length,(logicalMem M).k j=Lvm.QLink.laneK (canonicalWords ws) j:=by
  intro j hj
  rw [canonicalWords_length] at hj
  unfold logicalMem
  dsimp only
  rw [h _ (physicalWord_bounds enough hj)]
  unfold Lvm.QLink.laneK
  rw [canonicalWords_at ws hj]
end Multiproof.SmallCaps
end
