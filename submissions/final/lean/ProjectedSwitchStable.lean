import ProjectedSwitchCarry
import ProjectedQueryLate
import ProjectedStageExit
import ProjectedLateWire
import ProjectedSwitchCost
import ProjectedScalarRound

-- ProjectedSwitchOrder.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open ProjectedSampling ProjectedLedger ProjectedParser ProjectedShort
open ProjectedTranscript RecursionFast
abbrev Tape:=Stream .outer
abbrev Later (n:ℕ):=Digest→Tape→Plan n
namespace Query
variable {a:Stage}
def querySet (v:Stream a):Finset (ProjectedSampling.Site a):=univ.image (pos a v)
def uniq (v:Stream a):Fin (querySet v).card→ProjectedSampling.Site a:=(querySet v).orderEmbOfFin rfl
theorem uniq_bound (v:Stream a):(querySet v).card≤a.draws :=
  (card_image_le).trans (by rw [card_univ,Fintype.card_fin])
theorem uniq_sorted (v:Stream a):StrictMono (uniq v):=(orderEmbOfFin _ _).strictMono
theorem uniq_covers (v:Stream a) (i:Fin a.draws) :
    ∃ k,uniq v k=pos a v i:=by
  change pos a v i∈Set.range ((querySet v).orderEmbOfFin rfl)
  rw [range_orderEmbOfFin]
  exact mem_image_of_mem _ (mem_univ i)
private theorem dedup_sub : ∀ xs:List ℕ,xs.eraseDups.Sublist xs
  | [] => .slnil
  | x::xs => by
    rw [List.eraseDups_cons]
    exact .cons_cons _ ((dedup_sub _).trans (List.filter_sublist))
termination_by xs => xs.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le ..)
theorem sorted_order (xs:List ℕ):(sortedUnique xs).SortedLT :=
  ((List.sortedLE_mergeSort (l:=xs)).pairwise.sublist (dedup_sub _)).sortedLE.sortedLT_of_nodup (dedup_nodup _)
private theorem selected (v:Stream a) (j:ℕ) :
    j∈ProjectedParser.positions a (List.ofFn v) ↔ ∃ i,(pos a v i).val=j:=by
  simp only [ProjectedParser.positions,List.mem_flatMap,List.mem_ofFn,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,k,hk,rfl⟩
    have hi:i.val < rows a:=i.isLt
    let l:Fin a.draws:=⟨5*i.val+k,by rw [(fit a).1]; omega⟩
    have hl:l.val/5=i.val:=by dsimp [l];omega
    have hm:l.val%5=k:=by dsimp [l];omega
    rw [index_eq]
    refine ⟨l,?_⟩
    simp only [pos,Whir.posE2]
    simp only [hl,hm,Fin.eta]
  · rintro ⟨i,rfl⟩
    have hi:i.val / 5 < rows a :=
      (Nat.div_lt_iff_lt_mul (by decide:0 < 5)).mpr (i.isLt.trans_le (fit a).1.le)
    refine ⟨_,⟨⟨i.val/5,hi⟩,rfl⟩,i.val%5,Nat.mod_lt _ (by decide),?_⟩
    rw [index_eq]
    rfl
theorem wire_order (v:Stream a) :
    sortedUnique (ProjectedParser.positions a (List.ofFn v)) =
      List.ofFn (fun k => (uniq v k).val):=by
  refine (sorted_order _).eq_of_mem_iff ?_ ?_
  · rw [List.sortedLT_iff_pairwise,List.pairwise_ofFn]
    exact fun _ _ h => uniq_sorted v h
  intro j
  simp only [sortedUnique,List.mem_eraseDups,List.mem_mergeSort,List.mem_ofFn,selected]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨k,hk⟩:=uniq_covers v i
    exact ⟨k,congrArg Fin.val hk⟩
  · rintro ⟨k,rfl⟩
    have hk:uniq v k∈querySet v:=orderEmbOfFin_mem _ _ _
    obtain ⟨i,_,he⟩:=mem_image.mp hk
    exact ⟨i,congrArg Fin.val he⟩
variable {P:Log} {root:Digest} {v:Stream a} {rs:List OpenRow}
theorem rows_len (h:Authenticated P a root (List.ofFn v) rs) :
    (querySet v).card=rs.length:=by
  have he:=h.indices.trans (wire_order v)
  simpa only [List.length_map,List.length_ofFn] using (congrArg List.length he).symm
def openedRows (h:Authenticated P a root (List.ofFn v) rs) (k:Fin (querySet v).card) :=
  rs.get (Fin.cast (rows_len h) k)
theorem openedRows_index (h:Authenticated P a root (List.ofFn v) rs)
    (k:Fin (querySet v).card) :
    (openedRows h k).index=(uniq v k).val:=by
  have he:=h.indices.trans (wire_order v)
  have hm:=congrArg (fun l => l[k.val]?) he
  have hk:=k.isLt
  have hr:k.val < rs.length:=by rwa [← rows_len h]
  simpa [openedRows,List.getElem?_eq_getElem,hk,hr] using hm
private theorem covers_get {α:Type} {n:ℕ} {xs:List α} (h:n=xs.length)
    {x:α} (hx:x∈xs) : ∃ k:Fin n,xs.get (Fin.cast h k)=x:=by
  subst n
  exact List.mem_iff_get.mp hx
theorem all_rows (h:Authenticated P a root (List.ofFn v) rs)
    (row:OpenRow) (hr:row∈rs) :
    ∃ k,(uniq v k).val=row.index∧openedRows h k=row:=by
  obtain ⟨k,he⟩:=covers_get (rows_len h) hr
  change openedRows h k=row at he
  exact ⟨k,(openedRows_index h k).symm.trans (congrArg OpenRow.index he),he⟩
end Query
abbrev querySet:=Query.querySet (a:=.outer)
abbrev uniq:=Query.uniq (a:=.outer)
abbrev uniq_bound:=Query.uniq_bound (a:=.outer)
variable {P:Log} {root:Digest} {v:Tape} {rs:List OpenRow}
abbrev openedRows (h:Authenticated P .outer root (List.ofFn v) rs):=Query.openedRows h
theorem all_rows (h:Authenticated P .outer root (List.ofFn v) rs)
    (row:OpenRow) (hr:row∈rs) :
    ∃ k,(uniq v k).val=row.index∧openedRows h k=row:=Query.all_rows h row hr
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchLate.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open ProjectedSampling ProjectedLedger ProjectedTranscript RecursionFast
open scoped NNReal
open ProjectedShort ProjectedParser
def support (R:Outer) (Ω:Finset Site) (f:Site→E2) (x:Row) :=
  scalarAgree Ω f (ProjectedPack.linear R x)
def protectedSet (S:Finset Row) (R:Outer) (Ω:Finset Site) (f:Site→E2) :=
  S.biUnion fun x =>
    if (support R Ω f x).card < 211979 then support R Ω f x else ∅
theorem protected_size {S:Finset Row} (hs:S.card≤1)
    (R:Outer) (Ω:Finset Site) (f:Site→E2) :
    (protectedSet S R Ω f).card < Stage.outer.threshold:=by
  unfold protectedSet
  refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ 211978 ?_) ?_
  · intro x _
    split
    · omega
    · simp
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hs) (by decide)
theorem protected_mem {S:Finset Row} {R:Outer} {Ω:Finset Site} {f:Site→E2}
    {x:Row} (hx:x∈S) (hs:(support R Ω f x).card < 211979) :
    support R Ω f x ⊆ protectedSet S R Ω f:=by
  intro i hi
  exact mem_biUnion.mpr ⟨x,hx,by rwa [ite_eq_left hs]⟩
variable {n:ℕ} {u:Points} {a:E2 × E2} {r:Middle} {Y:Partial} {R:Outer}
  {Ω:Finset Site} {f:Site→E2} {root:Digest}
  {L tail:Log} {d:Digest} {c:ℕ} {rs:List OpenRow}
  {Z:Later n} {p:Digest} {v:Tape} {t:Fin n→Digest}
def oldBad (S:Finset Row) (R:Outer) (Ω:Finset Site) (f:Site→E2)
    (L:Log) (key:ByteArray) (root:Digest) (Z:Later n) :=
  (badAnswers L key ×ˢ (univ:Finset Tape)) ×ˢ (univ:Finset (Fin n→Digest)) ∪
    forged (P:=L) (a:=.outer) root Z (protectedSet S R Ω f)
theorem old_bound (hu:u∉collide (candidates r Y))
    (h : ¬Bad L) (hq:coinKey d c∉L.map Prod.fst) (hl:L.length < logCap)
    (hn:n≤logCap) (hc:potential L < 1) :
    mass (oldBad (pinned (candidates r Y) u a) R Ω f L (coinKey d c) root Z) ≤
      nn (charge (.projected .outerQueries)) + 1/2^153 :=
  forged_bound (a:=.outer) h hq hl hn root _ Z (protected_size (pin_unique hu a) R Ω f) hc
def canonical (L:Log) (root:Digest) (Ω:Finset Site) (f:Site→E2)
    (read:OpenRow→E2):Prop :=
  ∀ j:Site,∀ row:OpenRow,j.val=row.index →
    (∃ p,decodeBody .outer p=some row.body) →
    ∀ d,named L .outer root (height .outer) row.index
      (leafKey .outer row.index row.setup row.body,d)→j∈Ω∧read row=f j
def authentic (v:Tape) (rs:List OpenRow) (read:OpenRow→E2)
    (y:Fin (querySet v).card→E2):Prop :=
  ∀ row∈rs,∃ k,(uniq v k).val=row.index∧y k=read row
theorem reads_opened (h:Authenticated L .outer root (List.ofFn v) rs) (read:OpenRow→E2) :
    authentic v rs read (read ∘ openedRows h):=by
  intro row hrow
  obtain ⟨k,hi,he⟩:=all_rows h row hrow
  exact ⟨k,hi,congrArg read he⟩
private theorem match_mem {I α:Type} {X:Finset I} {f g:I→α} {j:I}
    (h:j∈X) (he:g j=f j):j∈scalarAgree X f g:=mem_filter.mpr ⟨h,he⟩
theorem old_support {S:Finset Row} {x:Row} {key:ByteArray}
    (hn:((p,v),t)∉oldBad S R Ω f L key root Z)
    (hp:p∈accepted .outer) (hx:x∈S)
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hw : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hm:Authenticated (L ++ tail) .outer root (List.ofFn v) rs)
    {read:OpenRow→E2} (hf:canonical L root Ω f read)
    {y:Fin (querySet v).card→E2} (ha:authentic v rs read y)
    (hy : ∀ k,ProjectedPack.linear R x (uniq v k)=y k) :
    211979≤(support R Ω f x).card:=by
  by_contra! hs
  refine hn ?_
  simp only [oldBad,mem_union,forged,mem_filter,mem_univ,true_and]
  refine Or.inr ⟨hp,?_⟩
  intro i
  refine (sampled_support hc hw hr hm (protectedSet S R Ω f)
    (fun row => row∈rs ∧ ∃ k,(uniq v k).val=row.index∧y k=read row)
    (fun row hrow => ⟨hrow,ha row hrow⟩) ?_ i).imp_right (ProjectedShort.change_suffix hi)
  rintro j row hi ⟨hrow,k,hk,he⟩ d hd
  have hj:j=uniq v k:=Fin.ext (hi.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hi (hm.paths row hrow).1.body d hd
  apply protected_mem hx hs
  exact match_mem hjΩ ((congrArg (ProjectedPack.linear R x) hj).trans ((hy k).trans (he.trans hh)))
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchTransfer.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open ProjectedSampling ProjectedLedger ProjectedTranscript RecursionFast
open scoped NNReal
open ProjectedShort (answer Wide BoundRoot)
open ProjectedParser (Authenticated OpenRow)
variable {n:ℕ} {u:Points} {a:E2 × E2} {r:Middle} {Y:Partial} {R:Outer}
  {Ω:Finset Site} {root:Digest} {rs:List OpenRow} {read:OpenRow→E2}
  {L tail:Log}
  {Z:Later n} {p:Digest} {v:Tape} {t:Fin n→Digest}
open ProjectedScalar.Probe (Table)
open ProjectedScalar.Gain (child)
abbrev FinalPair:=State E2 2 65536 (2^22)
def folded (T:FinalPair) (x:E2) (j:Site):=T.Y 0 j + x * T.Y 1 j
def flatWeight (w:Table E2 16):Row:=w ∘ bits.symm
theorem restore (x:Row):tab x ∘ bits.symm=x:=by
  funext j
  simp only [Function.comp_apply,tab,Equiv.apply_symm_apply]
theorem score_dot (w:Table E2 16) (x:Row) :
    inner (flatWeight w) x=ProjectedScalar.dot w (tab x):=by
  rw [inner,← bits.sum_comp]
  simp only [ProjectedScalar.dot,tab,flatWeight,Function.comp_apply,Equiv.symm_apply_apply]
private theorem child_eq {k n m:ℕ} (E:Encoder E2 k n) (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (T:State E2 2 k n) (x:E2) (v:Table E2 m) :
    scalarAgree Ω (fun j => T.Y 0 j + x * T.Y 1 j) (E (v ∘ e)) =
      child (terminalRow E e Ω T) x v:=by
  ext j
  simp only [scalarAgree,child,mem_filter]
  rfl
theorem support_child (R:Outer) (Ω:Finset Site) (T:FinalPair) (x:E2) (m:Row) :
    support R Ω (folded T x) m =
      child (terminalRow (ProjectedPack.linear R) bits.symm Ω T) x (tab m):=by
  rw [← child_eq,restore]
  rfl
theorem step {T:FinalPair} {x:E2} {key:ByteArray} {D:Decoder}
    (hd:Function.LeftInverse D (linear r))
    (hn:((p,v),t)∉oldBad (pinned (candidates r Y) u a) R Ω (folded T x) L key root Z)
    (hp:p∈accepted .outer)
    {y:Fin (querySet v).card→E2}
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hwide : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hrows:Authenticated (L ++ tail) .outer root (List.ofFn v) rs)
    (hf:canonical L root Ω (folded T x) read) (ha:authentic v rs read y)
    {w:Table E2 16} {σ z:E2}
    (hz:z∉carryBad r Y R (flatWeight w) σ (uniq v) y u a)
    {W:Word} (hw:valid (code r) (sites Y) 12905 D
        (carried Y R (flatWeight w) σ (uniq v) y u a z) W) :
    let m:=flatten D W
    encoded r (reshape m)=W∧m∈pinned (candidates r Y) u a ∧
      211979≤(child (terminalRow (ProjectedPack.linear R) bits.symm Ω T) x (tab m)).card ∧
      ProjectedScalar.dot w (tab m)=σ:=by
  obtain ⟨he,hm,hw,hy⟩:=(recover hd hz W).mp hw
  have hs:=old_support (n:=n) (L:=L) (key:=key) (S:=pinned (candidates r Y) u a)
    (R:=R) (Ω:=Ω) (root:=root) (f:=folded T x) (rs:=rs) (read:=read) (Z:=Z) (p:=p) (v:=v) (t:=t)
    (x:=flatten D W) (y:=y) hn hp hm hi hc hwide hr hrows hf ha hy
  rw [support_child] at hs
  rw [score_dot] at hw
  exact ⟨he,hm,hs,hw⟩
open ProjectedCoins
open ProjectedScalar (stepWeight stepTarget)
open ProjectedScalar.SoundFold (Draws)
abbrev Start:=State E2 16 65536 (2^22)
abbrev Rows16:=Group E2 16 (2^22)
abbrev Rows2:=Group E2 2 (2^22)
def inherited (T:FinalPair) (e:Draws E2 16 5) (x β:E2) :=
  flatWeight (stepWeight e (weightRow bits.symm T 0) (weightRow bits.symm T 1) x β)
theorem across {T:FinalPair} {S:Start} {x β:E2} {key:ByteArray} {D:Decoder}
    {D₀:ProjectedPack.decoder} {fold:Rows16→Rows2}
    {e:Draws E2 16 5} {b:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    (hd:Function.LeftInverse D (linear r))
    (hfour : ∀ m:Table E2 16,
      211979≤(child (terminalRow (ProjectedPack.linear R) bits.symm Ω T) x m).card →
      ProjectedScalar.dot (stepWeight e (weightRow bits.symm T 0) (weightRow bits.symm T 1) x β) m =
        stepTarget T.σ b g x β →
      repaired (ProjectedPack.linear R) D₀ bits.symm Ω 211977 2 S T fold x m)
    (hn:((p,v),t)∉oldBad (pinned (candidates r Y) u a) R Ω (folded T x) L key root Z)
    (hp:p∈accepted .outer)
    {y:Fin (querySet v).card→E2}
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hwide : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hrows:Authenticated (L ++ tail) .outer root (List.ofFn v) rs)
    (hf:canonical L root Ω (folded T x) read) (ha:authentic v rs read y)
    {z:Digest} (hg:z∈gate .outerCarry)
    (hz:z∉directBad .outerCarry (carryBad r Y R (inherited T e x β)
      (stepTarget T.σ b g x β) (uniq v) y u a))
    {W:Word} (hw:valid (code r) (sites Y) 12905 D (carried Y R (inherited T e x β)
      (stepTarget T.σ b g x β) (uniq v) y u a (scalarValue z)) W) :
    let m:=flatten D W
    encoded r (reshape m)=W∧m∈pinned (candidates r Y) u a ∧
    211979≤(support R Ω (folded T x) m).card ∧
    ∃ U,valid (ProjectedPack.code R) Ω 211977 D₀ S U ∧
      agree Ω S.Y U ⊆ support R Ω (folded T x) m ∧
      (support R Ω (folded T x) m \ agree Ω S.Y U).card≤2 ∧
      m=D₀ (fold U 0) + x • D₀ (fold U 1):=by
  simp only [directBad,gate,mem_filter,mem_univ,true_and] at hg hz
  have hβ:scalarValue z∉carryBad r Y R (inherited T e x β) (stepTarget T.σ b g x β)
      (uniq v) y u a:=fun h => hz ⟨hg,h⟩
  obtain ⟨he,hm,hs,hσ⟩:=step (r:=r) (D:=D) (L:=L) (key:=key) (n:=n)
    (p:=p) (v:=v) (t:=t) (Y:=Y) (R:=R) (Ω:=Ω) (root:=root) (rs:=rs) (read:=read)
    (Z:=Z) (u:=u) (a:=a) (T:=T) (x:=x) (z:=scalarValue z) (y:=y) (W:=W)
    (w:=stepWeight e (weightRow bits.symm T 0) (weightRow bits.symm T 1) x β)
    (σ:=stepTarget T.σ b g x β) hd hn hp hi hc hwide hr hrows hf ha hβ hw
  have hfix:=hfour _ hs hσ
  unfold repaired at hfix
  simp only [restore,← support_child] at hs hfix
  exact ⟨he,hm,hs,hfix⟩
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchCanonical.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
open ProjectedTranscript RecursionFast Lvm ProjectedLedger ProjectedParser
open Lvm.FS (Bytes qb_toQ)
open ProjectedShort (named named_unique)
open ProjectedPack (Wire)
def payload (b:Bytes) (i:Fin 24) :=
  FK.toBF64 (FK.ofBytes (word8 b (8*i.val)))
private theorem chunk {α:Type} (f:α→FK) (xs:List α) (k:ℕ) (hk:k < xs.length) :
    word8 (xs.flatMap fun j => (f j).toBytes.toList) (8*k)=(f xs[k]).toBytes:=by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,Nat.mul_zero]
      ext i hi
      simp only [word8,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,zero_add]
      rw [List.getElem?_append_left (by simp [hi]),Vector.getElem?_toList,
        Vector.getElem?_eq_getElem hi]
      rfl
    | succ k =>
      rw [List.getElem_cons_succ,← ih k (by simpa using hk)]
      ext i hi
      simp only [word8,Vector.getElem_ofFn,List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [Vector.length_toList];omega),
        Vector.length_toList,show 8*(k+1)+i-8=8*k+i by omega]
theorem payload_eq (p:Leaf) (i:Fin 24):payload p.body i=p.wire.payload i:=by
  rw [payload,Leaf.body,chunk p.limb _ _ (by simp)]
  simp only [List.getElem_finRange,FK.ofBytes_toBytes,Leaf.payload]
  rfl
theorem same_wire {p p':Leaf} (h:p.body=p'.body):p.wire=p'.wire:=by
  apply Wire.payload_injective
  funext i
  rw [← payload_eq,← payload_eq,h]
def decode (b:Bytes):Wire where
  wide i:=payload b (Fin.castSucc i)
  narrow:=ProjectedPack.short.symm (ProjectedPack.low (payload b 23))
theorem decode_body (p:Leaf):decode p.body=p.wire:=by
  have hx:(fun i:Fin 23 => payload p.body i.castSucc)=p.wire.wide:=by
    funext i
    simp [payload_eq,Wire.payload,i.isLt]
  have he:=ProjectedPack.scatter_digits p.wire.compact 32 0
  rw [Wire.expand_compact,Wire.scatter_packed] at he
  change ProjectedPack.low (p.wire.payload 23)=p.wire.compact 46 at he
  rw [Wire.narrow_scalar] at he
  rw [decode,hx,payload_eq,he,Equiv.symm_apply_apply]
def leafWidth:Stage→ℕ | .outer => 192 | .middle => 256
def bodyOf (a:Stage) (q:ByteArray):Bytes :=
  ((Lvm.FS.qb q).drop 32).take (leafWidth a)
theorem key_body {a:Stage} {b p:Bytes} (h:decodeBody a p=some b)
    (j:ℕ) (ds:List Digest) :
    bodyOf a (leafKey a j ds b)=b:=by
  have hsize:b.length=leafWidth a:=by
    cases a with
    | outer =>
      simp only [decodeBody,Option.map_eq_some_iff] at h
      obtain ⟨v,_,rfl⟩:=h
      exact v.body_length
    | middle =>
      simp only [decodeBody] at h
      split at h
      · cases h; change b.length=256; assumption
      · cases h
  rw [bodyOf,leafKey,qb_toQ,List.append_assoc,List.drop_left' (by simp [mask192]),
    List.take_left' hsize]
theorem key_injective_body {a:Stage} {b c p p':Bytes}
    (hb:decodeBody a p=some b) (hc:decodeBody a p'=some c)
    {j j':ℕ} {ds ds':List Digest} (he:leafKey a j ds b=leafKey a j' ds' c) :
    b=c:=by
  rw [← key_body hb j ds,he,key_body hc]
def namedBody (a:Stage) (L:Log) (root:Digest) (j:ℕ):Option Bytes :=
  if h : ∃ e,named L a root (height a) j e
  then some (bodyOf a (Classical.choose h).1) else none
theorem named_body {L:Log} (hl : ¬Bad L) {a:Stage} {root d:Digest} {j:ℕ}
    {ds:List Digest} {p b:Bytes} (h:decodeBody a p=some b)
    (hn:named L a root (height a) j (leafKey a j ds b,d)) :
    namedBody a L root j=some b:=by
  have he : ∃ e,named L a root (height a) j e:=⟨_,hn⟩
  rw [namedBody,dite_eq_left he,named_unique hl (Classical.choose_spec he) hn]
  exact congrArg some (key_body h _ _)
def wires (L:Log) (root:Digest):ProjectedPack.WireWord :=
  fun j => (namedBody .outer L root j.val).map decode
theorem named_wire {L:Log} (hl : ¬Bad L) {root d:Digest} {j:Site}
    {row:OpenRow} (hj:j.val=row.index)
    (h : ∃ p,decodeBody .outer p=some row.body)
    (hn:named L .outer root (height .outer) row.index
      (leafKey .outer row.index row.setup row.body,d)) :
    wires L root j=some (decode row.body):=by
  obtain ⟨p,hp⟩:=h
  rw [wires,hj,named_body hl hp hn]
  rfl
def projectPoint {b:ℕ} (P:Fin b→Fin b→E2) (U:Fin (b*2)→E2) (i:Fin b) :=
  U (finProdFinEquiv (i,0)) + ProjectedMatrix.act P (fun k => U (finProdFinEquiv (k,1))) i
theorem column {b n:ℕ} (P:Fin b→Fin b→E2) (Y:Group E2 (b*2) n) (j:Fin n) :
    (fun i => projectRows P Y i j)=projectPoint P (fun i => Y i j):=by
  funext i
  rw [projectRows,mix_at]
  rfl
def layers {n:ℕ} (A:Fin 8→Fin 8→E2) (B:Fin 4→Fin 4→E2) (C:Fin 2→Fin 2→E2)
    (Y:Group E2 16 n):Group E2 2 n:=projectRows C (projectRows B (projectRows A Y))
def atPoint (A:Fin 8→Fin 8→E2) (B:Fin 4→Fin 4→E2)
    (C:Fin 2→Fin 2→E2) (x:E2) (m:Fin 16→E2) :=
  let y:=projectPoint C (projectPoint B (projectPoint A m))
  y 0 + x * y 1
theorem atPoint_eq {n:ℕ} (A:Fin 8→Fin 8→E2) (B:Fin 4→Fin 4→E2)
    (C:Fin 2→Fin 2→E2) (x:E2) (Y:Group E2 16 n) (j:Fin n) :
    atPoint A B C x (fun i => Y i j)=layers A B C Y 0 j + x * layers A B C Y 1 j:=by
  rw [atPoint,← column,← column,← column]
  rfl
def readFolded (A:Fin 8→Fin 8→E2) (B:Fin 4→Fin 4→E2)
    (C:Fin 2→Fin 2→E2) (x:E2) (row:OpenRow) :=
  atPoint A B C x (decode row.body).packed
theorem canonical_fold {L:Log} (hl : ¬Bad L) (root:Digest) {T:FinalPair}
    {A:Fin 8→Fin 8→E2} {B:Fin 4→Fin 4→E2} {C:Fin 2→Fin 2→E2}
    (ht:T.Y=layers A B C (ProjectedPack.received (wires L root))) (x:E2) :
    canonical L root (ProjectedPack.sites (wires L root)) (folded T x) (readFolded A B C x):=by
  intro j row hj h d hn
  have hw:=named_wire hl hj h hn
  constructor
  · simp only [ProjectedPack.sites,mem_filter,mem_univ,hw,Option.isSome_some,true_and]
  · rw [readFolded,folded,ht,← atPoint_eq]
    have he:(fun i => ProjectedPack.received (wires L root) i j)=(decode row.body).packed:=by
      funext i
      rw [ProjectedPack.received,ProjectedPack.partialWord,hw]
      rfl
    rw [he]
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchStable.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open ProjectedTranscript RecursionFast ProjectedLedger ProjectedParser ProjectedSampling
open ProjectedShort (named first Entry Loc named_unique named_mem BoundRoot root_before)
variable {P T:Log} {a:Stage} {root:Digest}
theorem first_append {l:Loc} {p e:Entry} (hp:p∈P) :
    first (P ++ T) l p e↔first P l p e:=by
  have hlen:=List.idxOf_lt_length_of_mem hp
  constructor
  · rintro ⟨he,hq,hr,hlt,hfirst⟩
    rw [List.idxOf_append_of_mem hp] at hlt
    have he':e∈P:=by
      by_contra nh
      rw [List.idxOf_append_of_notMem nh] at hlt
      omega
    rw [List.idxOf_append_of_mem he'] at hlt
    refine ⟨he',hq,hr,hlt,?_⟩
    intro f hf hq' hr'
    have hu:=hfirst f (List.mem_append_left _ hf) hq' hr'
    rwa [List.idxOf_append_of_mem hf,List.idxOf_append_of_mem he'] at hu
  · rintro ⟨he,hq,hr,hlt,hfirst⟩
    refine ⟨List.mem_append_left _ he,hq,hr,?_,?_⟩
    · rwa [List.idxOf_append_of_mem hp,List.idxOf_append_of_mem he]
    intro f _ hq' hr'
    rw [List.idxOf_append_of_mem he]
    by_cases hf:f∈P
    · rw [List.idxOf_append_of_mem hf]
      exact hfirst f hf hq' hr'
    · rw [List.idxOf_append_of_notMem hf]
      omega
def present (P:Log) (root:Digest):Prop := ∃ e∈P,e.2=root
theorem named_append (h : ¬Bad (P ++ T)) (hr:present P root)
    {d j:ℕ} {e:Entry} :
    named (P ++ T) a root d j e↔named P a root d j e:=by
  induction d generalizing j e with
  | zero =>
    obtain ⟨u,hu,he⟩:=hr
    constructor
    · intro hn
      have eq:e=u:=named_unique h hn ⟨hn.1,List.mem_append_left _ hu,he⟩
      exact ⟨hn.1,eq.symm ▸ hu,hn.2.2⟩
    · rintro ⟨hj,hp,hv⟩
      exact ⟨hj,List.mem_append_left _ hp,hv⟩
  | succ d ih =>
    constructor
    · rintro ⟨p,hp,he⟩
      have hp':=ih.mp hp
      exact ⟨p,hp',(first_append (named_mem hp')).mp he⟩
    · rintro ⟨p,hp,he⟩
      exact ⟨p,ih.mpr hp,(first_append (named_mem hp)).mpr he⟩
theorem stable_body (h : ¬Bad (P ++ T)) (hr:present P root) (j:ℕ) :
    namedBody a (P ++ T) root j=namedBody a P root j:=by
  have he:(∃ e,named (P ++ T) a root (height a) j e) ↔
      ∃ e,named P a root (height a) j e:=exists_congr fun _ => named_append h hr
  by_cases hx : ∃ e,named P a root (height a) j e
  · rw [namedBody,namedBody,dite_eq_left (he.mpr hx),dite_eq_left hx]
    rw [named_unique h (Classical.choose_spec (he.mpr hx))
      ((named_append h hr).mpr (Classical.choose_spec hx))]
  · rw [namedBody,namedBody,dite_eq_right (mt he.mp hx),dite_eq_right hx]
theorem stable_wires (h : ¬Bad (P ++ T)) (hr:present P root) :
    wires (P ++ T) root=wires P root:=by
  funext j
  rw [wires,wires,stable_body h hr]
theorem path_root {L:Log} {d j:ℕ} {v:Digest}
    (hp:AuthPath L a root (d+1) j v) :
    ∃ e∈L,projRoot e.1∧e.2=root:=by
  induction d generalizing j v with
  | zero =>
    obtain ⟨l,r,z,_,hm,hh⟩:=hp
    rw [AuthPath,show widthAt a 0=256 by rfl,trim_root] at hh
    refine ⟨_,hm,?_,hh.2⟩
    rw [hh.1]
    exact ProjectedParser.parent_root ..
  | succ d ih =>
    obtain ⟨l,r,z,_,_,hh⟩:=hp
    exact ih hh
theorem present_of_auth (h : ¬Bad (P ++ T)) (hr:BoundRoot P root)
    {v:Stream a} {rs:List OpenRow}
    (hm:Authenticated (P ++ T) a root (List.ofFn v) rs) :
    present P root:=by
  let i:Fin a.draws:=⟨0,by cases a <;> decide⟩
  obtain ⟨row,_,_,_,hp⟩:=hm.cover (ProjectedShort.expansion_selected a v i)
  obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero (show height a≠0 by cases a <;> decide)
  rw [hd] at hp
  obtain ⟨e,he,hq,heq⟩:=path_root hp
  exact ⟨e,root_before h (heq.symm ▸ hr) hq he,heq⟩
theorem bound_extend (h:BoundRoot P root) (T:Log):BoundRoot (P ++ T) root:=by
  obtain ⟨e,he,hroot⟩:=h
  exact ⟨e,List.mem_append_left _ he,hroot⟩
theorem prefix_of_auth {U:Log} (h : ¬Bad ((P ++ T) ++ U)) (hr:BoundRoot P root)
    {v:Stream a} {rs:List OpenRow}
    (hm:Authenticated ((P ++ T) ++ U) a root (List.ofFn v) rs) :
    present P root:=by
  rw [List.append_assoc] at h hm
  exact present_of_auth h hr hm
open ProjectedMatrix (shearP readShear)
def readQuery (t₀:Fin 92→E2) (x₀:E2) (t₁:Fin 16→E2) (x₁:E2) (t₂:Fin 3→E2)
    (x:E2):=readFolded (shearP (by decide:4≤8) (readShear 60 8 t₀) x₀)
      (shearP (by decide:4≤4) (readShear 0 4 t₁) x₁) (traceP (tripleOrder E2 t₂)) x
theorem canonical_prefix {U:Log} (h : ¬Bad ((P ++ T) ++ U)) (hr:BoundRoot P root)
    {v:Tape} {rs:List OpenRow}
    (hm:Authenticated ((P ++ T) ++ U) .outer root (List.ofFn v) rs)
    (Q:FinalPair) (t₀:Fin 92→E2) (x₀:E2) (t₁:Fin 16→E2) (x₁:E2) (t₂:Fin 3→E2) (x:E2)
    (hy:Q.Y=layers (shearP (by decide:4≤8) (readShear 60 8 t₀) x₀)
      (shearP (by decide:4≤4) (readShear 0 4 t₁) x₁) (traceP (tripleOrder E2 t₂))
      (ProjectedPack.received (wires P root))) :
    canonical (P ++ T) root (ProjectedPack.sites (wires P root)) (folded Q x)
      (readQuery t₀ x₀ t₁ x₁ t₂ x):=by
  have hp:=prefix_of_auth h hr hm
  have h':=clean_prefix h
  have he:=stable_wires h' hp
  rw [← he] at hy ⊢
  dsimp only [readQuery]
  exact canonical_fold h' root hy x
end
end Lvm6.ProjectedSwitch
end
