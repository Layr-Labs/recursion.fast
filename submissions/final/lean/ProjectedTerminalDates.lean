import ProjectedTerminalSpec
import ProjectedRetro

-- ProjectedTerminalSnap.lean
section
namespace Lvm6.ProjectedTerminalSnap
open LeanVM.Parameters Lvm6.Whir Lvm6.Params17BS
open LeanVM.Protocol.Compile (Ev WellShaped commits)
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open Lvm6.ProjectedTerminalWire Lvm6.ProjectedTerminalSpec
open Lvm6.ProjectedParser ProjectedTranscript
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {L:Log} {root:Digest} {gj pos:ℕ}
def Frozen (L:Log) (root:Digest) (j:ℕ):Prop :=
  ∀ e∈L,e.2=root→IsRootQ e.1→e∈L.take j
theorem freeze {i:Fin L.length} {d:Digest} (h : ¬ProjectedTranscript.Bad L)
    (he:L[i.val].1=rustKey d (pqDomain ++ root.toList)) :
    Frozen L root i.val:=by
  intro e heL hr ht
  obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp heL
  rw [← hr] at he
  have hji:=terminal_root_before h i.isLt hj ht he
  have hjt:j < (L.take i.val).length:=by rw [List.length_take]; omega
  simpa only [List.getElem_take] using List.getElem_mem hjt
theorem Frozen.mono {j:ℕ} (h:Frozen L root j) (hle:j≤gj) :
    Frozen L root gj:=by
  intro e he hr ht
  have hm:=h e he hr ht
  have hh:L.take j=(L.take gj).take j:=by
    rw [List.take_take,Nat.min_eq_left hle]
  rw [hh] at hm
  exact List.mem_of_mem_take hm
def hide (σ:Snap):Snap:=fun i p => if i=2 then σ i p else ∅
structure LastLayout (S:Scheme):Prop where
  dec:S.decK=kOfBytes
  leaf:S.occ 22 32=32
  first:min (S.occ 23 43) 43=43
def ci (root:Digest):CapI:=⟨22,32,0,[root]⟩
def caps (root:Digest):List CapI :=
  [⟨23,43,0,[]⟩,⟨22,32,0,[]⟩,ci root]
def cuts (j:ℕ):List ℕ:=[0,0,j]
def canonical (S:Scheme) (L:Log) (root:Digest) (j:ℕ) :=
  wordOfMchg S (L.take j) 2 (ci root)
def snapshot (S:Scheme) (L:Log) (root:Digest) (j:ℕ) :=
  hide (logSnap S L (caps root) (cuts j))
theorem caps_ok {S:Scheme} (hs:LastLayout S) {j:ℕ} (hj:j≤L.length)
    (hf:Frozen L root j):CapsMchgOK S L (caps root) (cuts j):=by
  refine ⟨rfl,show 3≤3 from le_rfl,?_⟩
  intro i v hv
  have hi:=(List.getElem?_eq_some_iff.mp hv).1
  change i < 3 at hi
  interval_cases i <;> simp only [caps,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.some.injEq] at hv <;> subst v
  · exact ⟨rfl,rfl,by unfold Scheme.lb; rw [hs.first]; rfl,Nat.zero_le _,by simp⟩
  · exact ⟨rfl,rfl,by unfold Scheme.lb; rw [hs.leaf]; rfl,Nat.zero_le _,by simp⟩
  · refine ⟨rfl,rfl,by unfold Scheme.lb ci; rw [hs.leaf]; rfl,hj,?_⟩
    intro a ha
    have h:root=a:=Option.some.inj ha
    subst a
    exact hf
theorem snap_ok {S:Scheme} (hs:LastLayout S) {j:ℕ} (hj:j≤L.length)
    (hf:Frozen L root j) {h:List Ev}
    (hh:(commits h)[2]? = some (22,32,canonical S L root j)) :
    SnapOKθ (rootAmb S L (caps root) (cuts j)) h (snapshot S L root j):=by
  intro i ht wd W hc
  by_cases hi:i=2
  · subst i
    rw [hh,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl,rfl⟩:=hc
    let h':List Ev:=[
      .commit 23 43 (wordOfMchg S (L.take 0) 0 ⟨23,43,0,[]⟩),
      .commit 22 32 (wordOfMchg S (L.take 0) 1 ⟨22,32,0,[]⟩),
      .commit 22 32 (canonical S L root j)]
    have ha:AlignMchg S L (caps root) (cuts j) h':=rfl
    have hx:=snapOKθ_logSnap S ha (caps_ok hs hj hf) 2 22 32 (canonical S L root j) rfl
    simp only [snapshot,hide,ite_true]
    exact hx
  · simp [snapshot,hide,hi]
theorem Frozen.take {j:ℕ} (h:Frozen L root j) (hj:j≤gj) :
    Frozen (L.take gj) root j:=by
  intro e he hr ht
  rw [List.take_take,Nat.min_eq_left hj]
  exact h e (List.mem_of_mem_take he) hr ht
theorem canonical_at (S:Scheme) {j:ℕ} (hj:j≤gj) :
    canonical S (L.take gj) root j=canonical S L root j:=by
  rw [canonical,List.take_take,Nat.min_eq_left hj]
  rfl
theorem snapshot_at {S:Scheme} (hs:LastLayout S) {j:ℕ}
    (hj:j≤gj) (hg:gj≤L.length) (hf:Frozen L root j) {h:List Ev}
    (hh:(commits h)[2]? = some (22,32,canonical S L root j)) :
    SnapOKθ (rootAmb S L (caps root) (cuts j)) h (snapshot S (L.take gj) root j):=by
  have hlen:j≤(L.take gj).length:=by rw [List.length_take]; omega
  have h₁:=snap_ok hs hlen (hf.take hj) (h:=h) (by rwa [canonical_at S hj])
  have h₂:=rootAmb_mono S (suf:=L.drop gj) (caps_ok hs hlen (hf.take hj))
  rw [List.take_append_drop] at h₂
  exact h₁.mono h₂
theorem price_amb {S:Scheme} (hs:LastLayout S) {j:ℕ}
    (hj:j≤L.length) (hf:Frozen L root j) (hb : ¬ProjectedTranscript.Bad L) :
    rootAmb S L (caps root) (cuts j)≤ambOfLog L :=
  fun i => rootAmb_le_hitLeaves S (clean_full hb) (caps_ok hs hj hf) i
theorem length_at {d:ℕ} (hd:d < 22):mchgBits 2 (d+1)≤248:=by
  have ha:(List.range 22).all (fun i => decide (mchgBits 2 (i+1)≤248))=true:=by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ha d (List.mem_range.mpr hd))
theorem from_reach {d i:ℕ} {e:ByteArray × Digest}
    (h:(i,e)∈reachEntries L 2 root d):e∈L:=by
  cases d with
  | zero =>
    simp only [reachEntries,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,
      Prod.mk.injEq] at h
    obtain ⟨e',⟨he',_,_⟩,_,rfl⟩:=h
    exact he'
  | succ d => exact (mem_reachEntries_succ.mp h).1
theorem earlier_child {d:ℕ} (hd:d < 22)
    (hq : ∀ e,L[gj]? = some e→mchgMeta e.1=none) (ht : ¬BadTop L)
    (hr:Early L gj root pos) {q:ℕ} (heq:q=pos / 2^(22-(d+1)))
    {ep e:ByteArray × Digest} (hparent:(q/2,ep)∈reachEntries (L.take gj) 2 root d)
    (hpMeta:mchgMeta ep.1=some (true,2,d,q/2,mchgBits 2 d)) (he:e∈L)
    {b:Bool} (hm:mchgMeta e.1=some (b,2,d+1,q,mchgBits 2 (d+1)))
    (he₁:trimMchg (mchgBits 2 (d+1)) e.2 =
      childMchg (mchgBits 2 (d+1)) ep.1 (q%2)) :
    e∈L.take gj:=by
  obtain ⟨t,htL,hLt⟩:=List.mem_iff_getElem.mp he
  have he':L[t]? = some e:=by rw [List.getElem?_eq_getElem htL,hLt]
  rcases lt_trichotomy t gj with h | h | h
  · have hi:t < (L.take gj).length:=by rw [List.length_take]; omega
    rw [← hLt,← List.getElem_take (i:=t) (h:=hi)]
    exact List.getElem_mem hi
  · subst t
    have hn:=hq e he'
    rw [hm] at hn
    contradiction
  · rcases (length_at hd).eq_or_lt with hb|hb
    · have hp:ep∈L.take t:=by
        have ha:=from_reach hparent
        rw [show L.take gj=(L.take t).take gj by rw [List.take_take,Nat.min_eq_left h.le]] at ha
        exact List.mem_of_mem_take ha
      apply False.elim
      apply ht
      refine ⟨t,htL,2,d+1,by omega,hb,?_⟩
      rw [hLt]
      refine ⟨b,q,hm,?_⟩
      unfold exposedMchg
      refine Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨ep,List.mem_filter.mpr ⟨hp,?_⟩,he₁.symm⟩))
      simp [hpMeta]
    · subst q
      apply False.elim
      apply hr (d+1) (by omega) hd t e h htL he' b _ hm hb
      rw [reachDigestsAt,he₁]
      exact Finset.mem_image.mpr ⟨(_,ep),Finset.mem_filter.mpr ⟨hparent,rfl⟩,rfl⟩
theorem prefix_entry (hf:Frozen L root gj)
    (hq : ∀ e,L[gj]? = some e→mchgMeta e.1=none) (ht : ¬BadTop L)
    (hr:Early L gj root pos) {n level:ℕ} (hs:level+n=22)
    {q:ℕ} (heq:q=pos / 2^level) (hp:q < 2^n)
    {e:ByteArray × Digest} (he:e∈L)
    {b:Bool} (hm:mchgMeta e.1=some (b,2,n,q,mchgBits 2 n))
    {ss:List Digest} (hc:CompactB.ClimbLog L 2 22 n level pos e.2 ss root) :
    (q,e)∈reachEntries (L.take gj) 2 root n:=by
  induction n generalizing level q e b ss with
  | zero =>
    cases ss with
    | cons => contradiction
    | nil =>
      change e.2=root at hc
      have hi:=(mchgMeta_bounds hm).2.2.2.2.1.mpr (by decide)
      have hq0:q=0:=by omega
      subst b
      rw [hq0] at hm ⊢
      unfold reachEntries
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (hf e he hc ⟨_,_,_,_,hm⟩),hc,hm⟩,rfl⟩
  | succ d ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨ep,hfind,hcl⟩:=hc
      have hl:22-1-level=d:=by omega
      have hdiv:pos >>> (level+1)=q/2:=by
        rw [Nat.shiftRight_eq_div_pow,heq,Nat.div_div_eq_div_mul,Nat.pow_succ]
      have hbit:(if pos.testBit level then 1 else 0)=q % 2:=by
        rw [heq]
        cases hb:pos.testBit level
        · exact ((CompactB.testBit_eq_div_mod pos level).mp hb).symm
        · have hne:pos / 2^level % 2≠0:=by
            intro hz
            have hf:=(CompactB.testBit_eq_div_mod pos level).mpr hz
            rw [hb] at hf
            contradiction
          simp only [ite_true]
          omega
      have hpos:q/2 < 2^d:=by rw [pow_succ] at hp; omega
      have hem:ep∈L:=List.mem_of_find?_eq_some hfind
      have eh:ep.1=pathQueryMchg 2 d (q/2) e.2 s (q%2):=by
        have hx:=List.find?_some hfind
        simpa only [CompactB.branchInputMchg_eq,hl,hdiv,hbit,decide_eq_true_eq] using hx
      have hpm:mchgMeta ep.1=some (true,2,d,q/2,mchgBits 2 d):=by
        rw [eh]
        exact mchgMeta_pathQueryMchg (by decide) (show d < 22 by omega) hpos _ _ _
      have hparent:=ih (level:=level+1) (by omega)
        (by rw [← hdiv,Nat.shiftRight_eq_div_pow]) hpos hem hpm hcl
      have hdig:trimMchg (mchgBits 2 (d+1)) e.2 =
          childMchg (mchgBits 2 (d+1)) ep.1 (q%2):=by
        rw [eh,childMchg_pathQueryMchg]
      have hidx:q=pos / 2^(22-(d+1)):=by
        rw [show 22-(d+1)=level by omega]
        exact heq
      have he':=earlier_child (by omega) hq ht hr hidx hparent hpm he hm hdig
      exact mem_reachEntries_succ.mpr ⟨he',⟨b,_,hm⟩,ep,hparent,hdig⟩
theorem row_mem {S:Scheme} (hs:LastLayout S) (hf:Frozen L root gj)
    (hq : ∀ e,L[gj]? = some e→mchgMeta e.1=none) (ht : ¬BadTop L)
    {x:CompactB.Prefix} (hr:Early L gj root x.position) (hp:x.position < 2^22)
    (he:x.current=root) (h:CompactB.PrefixOk L 2 22 256 22 x) (j:ℕ) :
    padRowOf kOfBytes 32 32 x.row.data.toList ∈
      snapshot S (L.take gj) root j 2 (x.position % 2^22):=by
  obtain ⟨hsz,_,e,hfind,hcl⟩:=h
  have hem:e∈L:=List.mem_of_find?_eq_some hfind
  have heq:e.1=leafQueryMchg 2 x.position x.row.data.toList:=by
    simpa only [CompactB.leafInputMchg_eq,decide_eq_true_eq] using List.find?_some hfind
  have hlen:x.row.data.toList.length=256:=by
    rw [Array.length_toList]
    exact hsz
  have hmeta:mchgMeta e.1=some (false,2,22,x.position,mchgBits 2 22):=by
    rw [heq]
    exact mchgMeta_leafQueryMchg (by decide) hp hlen
  rw [he] at hcl
  have hm:=prefix_entry hf hq ht hr (level:=0) (n:=22) rfl (by simp) hp hem hmeta hcl
  have hrow:S.padRow (ci root) ((Lvm.FS.qb e.1).drop (mchgLeafPad 2)) =
      padRowOf kOfBytes 32 32 x.row.data.toList:=by
    rw [heq,leafQueryMchg,qb_toQ,List.append_assoc,List.drop_left' (by simp)]
    have hlb:x.row.data.toList.length=S.lb (ci root):=by
      rw [hlen,Scheme.lb,ci]
      simp [hs.leaf]
    rw [padRow_append_suf S (ci root) _ _ hlb,Scheme.padRow,ci]
    simp only [hs.dec,hs.leaf]
  simp only [snapshot,hide,ite_true,Nat.mod_eq_of_lt hp]
  rw [logSnap_root S (show (caps root)[2]? = some (ci root) from rfl)
    (show (ci root).cap[0]? = some root from rfl)]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(x.position,e),Finset.mem_filter.mpr ⟨hm,rfl⟩,hrow⟩)
end
end Lvm6.ProjectedTerminalSnap
end

-- ProjectedRetroTrace.lean
section
namespace Lvm6.ProjectedRetro
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS
open ProjectedTranscript ProjectedParser ProjectedTerminalSpec
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
theorem owner_at {L:Log} (h : ¬ProjectedTranscript.Bad L) {t:ℕ} {i:Fin L.length} (hi:i.val < t) :
    owner (L.take t) L[i.val].2=L[i.val].1:=by
  have hm:L[i.val]∈L.take t:=by
    have hl:i.val < (L.take t).length:=by rw [List.length_take]; exact lt_min hi i.isLt
    simpa only [List.getElem_take] using List.getElem_mem hl
  unfold owner
  cases he:(L.take t).find? (fun e => e.2=L[i.val].2) with
  | none => exact False.elim (List.find?_eq_none.mp he _ hm (by simp))
  | some e =>
    have he':=List.mem_of_find?_eq_some he
    have hx:e.2=L[i.val].2:=by simpa using List.find?_some he
    obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem ((List.take_sublist t L).subset he')
    have hu:=unique_answer h hj i.isLt hx
    simp [hu]
theorem follow_at {L:Log} (h : ¬ProjectedTranscript.Bad L) {t:ℕ} {a:Digest}
    {is:List (Fin L.length)} {i:Fin L.length}
    (hs:history L a (is ++ [i])) (ht : ∀ j∈is ++ [i],j.val < t) :
    follow (L.take t) is.length a=rootSlot L[i.val].1:=by
  induction is generalizing a with
  | nil =>
    have he:L[i.val].2=a:=hs.1
    rw [List.length_nil,follow,←he,owner_at h (ht i (by simp))]
  | cons j js ih =>
    have he:L[j.val].2=a:=hs.1
    rw [List.length_cons,follow,←he,owner_at h (ht j (by simp))]
    exact ih hs.2 (fun k hk => ht k (List.mem_cons_of_mem _ hk))
theorem root_seed (lo hi tag:ℕ) (d:Digest) (data:Bytes) (h:32≤data.length) :
    rootSlot (seedKey lo hi tag d data)=dg data:=by
  rw [rootSlot,ite_eq_right (by rw [seed_size];omega)]
  unfold win seedKey
  rw [qb_toQ,List.drop_left' (by simp:(header lo hi tag data.length ++ d.toList).length=80)]
  ext i hi
  have hi':i < data.length:=by omega
  simp [dg,pad,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_left hi',hi']
theorem split {L:Log} {d f:Digest} {ps:List Bytes} {is:List (Fin L.length)}
    (h:rustTrace L d ps is f) (n:ℕ) :
    ∃ a,rustTrace L d (ps.take n) (is.take n) a ∧
      rustTrace L a (ps.drop n) (is.drop n) f:=by
  induction n generalizing d ps is with
  | zero => exact ⟨d,rfl,h⟩
  | succ n ih =>
    cases ps with
    | nil =>
      cases is with
      | nil => exact ⟨d,rfl,h⟩
      | cons => exact False.elim h
    | cons p ps =>
      cases is with
      | nil => exact False.elim h
      | cons j js =>
        obtain ⟨a,h1,h2⟩:=ih h.2
        exact ⟨a,⟨h.1,h1⟩,h2⟩
variable {L:Log} {pub:Public} {prev f:Digest} {packet:ByteArray}
    {o:Opening} {is:List (Fin L.length)}
theorem tail_size {r:CompactB.Reader} {d:Digest}
    (h:rustTrace L d (tailPayloads r) is f):is.length=112 :=
  (rustTrace_length h).trans (tail_count _)
theorem at_draw {r:CompactB.Reader} {d:Digest}
    (h:rustTrace L d (tailPayloads r) is f) {j:ℕ} (hj:j < 2)
    {g:Fin L.length} (hg:is[110+j]? = some g) :
    L[g.val].1.size=(if j=0 then 40 else 32)∧select L[g.val].1 = .chain:=by
  have hl:(is.drop 110).length=2:=by rw [List.length_drop,tail_size h]
  obtain ⟨g₀,g₁,he⟩:=List.length_eq_two.mp hl
  obtain ⟨a,_,h₁⟩:=split h 110
  have hp:(tailPayloads r).drop 110=[move r 1920 0 4,[]]:=rfl
  rw [hp,he] at h₁
  have h₀:L[g₀.val].1.size=40:=by rw [h₁.1,rust_size]; simp [move,block_len]
  have h₂:L[g₁.val].1.size=32:=by rw [h₁.2.1,rust_size]; rfl
  rw [← List.getElem?_drop,he] at hg
  interval_cases j
  · have hm:g₀=g:=Option.some.inj hg
    subst g
    exact ⟨h₀,chain_select (by rw [h₀]; decide +kernel)⟩
  · have hm:g₁=g:=Option.some.inj hg
    subst g
    exact ⟨h₂,chain_select (by rw [h₂]; decide +kernel)⟩
theorem path {r:CompactB.Reader} {d:Digest} (h:rustTrace L d (tailPayloads r) is f)
    (i:Fin 9) : ∃ gj:Fin L.length,is[110+i.val/5]? = some gj ∧
    select L[gj.val].1 = .chain:=by
  have hl:110+i.val/5 < is.length:=by rw [tail_size h]; omega
  exact ⟨_,List.getElem?_eq_getElem hl,(at_draw h (by omega) (List.getElem?_eq_getElem hl)).2⟩
theorem trace_draw {r:CompactB.Reader} {d:Digest} (h:rustTrace L d (tailPayloads r) is f)
    {j:ℕ} {g:Fin L.length} (hg:is[j]? = some g) :
    Extends L d (previous L[g.val].1) j:=by
  obtain ⟨a,ha,ht⟩:=split h j
  have he:is.drop j=g :: is.drop (j+1):=by rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hg).1]; simp [(List.getElem?_eq_some_iff.mp hg).2]
  rw [he] at ht
  have hL (p:Bytes) (hp:p∈tailPayloads r):32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_right
    rw [← tail_lengths r]
    exact List.mem_map_of_mem hp
  have ha':previous L[g.val].1=a:=by
    have hn : ∀ (ps:List Bytes),ps=(tailPayloads r).drop j →
        rustTrace L a ps (g::is.drop (j+1)) f→previous L[g.val].1=a:=by
      intro ps hp hs
      cases ps with
      | nil => exact False.elim hs
      | cons p ps =>
        have he':p∈tailPayloads r:=List.mem_of_mem_drop (by rw [← hp]; simp)
        rw [hs.1]
        exact previous_rust a (chain_select (by rw [rust_size]; exact hL p he'))
    exact hn _ rfl ht
  rw [ha']
  intro xs hx
  refine ⟨(is.take j).reverse,?_,history_append hx ha (fun p hp => hL p (List.mem_of_mem_take hp))⟩
  have hj:=(List.getElem?_eq_some_iff.mp hg).1
  rw [List.length_reverse,List.length_take,min_eq_left hj.le]
theorem reconstruct (h:ParsedLog L pub prev packet o) (hc : ¬ProjectedTranscript.Bad L)
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f)
    {j:ℕ} (hj:j < 2) {g:Fin L.length} (hg:is[110+j]? = some g)
    {t:ℕ} (hgt:g.val < t) :
    drawRoot (L.take t) g.val=o.core.samples.root:=by
  obtain ⟨_,_,_,_,ho⟩:=h.core.stage
  have hb:=(Extends.step ho.first.nonce (previous_coin ..)).trans ho.last.path
  have hd:=hb.trans (trace_draw ht hg)
  obtain ⟨k,hk,hkey⟩:=List.getElem_of_mem ho.first.seed
  let s:Fin L.length:=⟨k,hk⟩
  obtain ⟨xs,hlen,hs⟩:=hd [s] (by simp [history,s,hkey])
  have hv:history L L[g.val].2 (g::(xs++[s])):=⟨rfl,hs⟩
  have hp : ∀ z∈xs++[s],z.val < t:=fun z hz =>
    lt_trans ((List.pairwise_cons.mp (history_before hc hv)).1 z hz) hgt
  have he:(L.take t)[g.val]? = some L[g.val]:=by
    rw [List.getElem?_take,ite_eq_left hgt,List.getElem?_eq_getElem g.isLt]
  have hl:(if L[g.val].1.size=40 then 113 else 114)=xs.length:=by
    rw [(at_draw ht hj hg).1,hlen]
    split_ifs <;> omega
  rw [drawRoot,he]
  simp only [hl,follow_at hc hs hp]
  change rootSlot L[k].1=_
  rw [hkey,root_seed _ _ _ _ _ (by rw [h.core.binding.2.2.1]; decide)]
  exact h.core.tape.2.2.1.symm
theorem pass_choice (h:ParsedLog L pub prev packet o) (hc : ¬ProjectedTranscript.Bad L)
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f)
    (ha:o.terminalDraws=answers L is)
    {j:ℕ} (hj:j < 2) {g:Fin L.length} (hg:is[110+j]? = some g) :
    powOK6T (mchgQT.getD 2 0) L[g.val].2=true ∨
      isPowCont 2 (L.take g.val) L[g.val].1:=by
  have hl:(is.drop 110).length=2:=by rw [List.length_drop,tail_size ht]
  obtain ⟨g₀,g₁,he⟩:=List.length_eq_two.mp hl
  obtain ⟨a,_,h₁⟩:=split ht 110
  have hp:(tailPayloads o.core.suffix).drop 110=[move o.core.suffix 1920 0 4,[]]:=rfl
  rw [hp,he] at h₁
  have hg₀:powOK6T (2^49) L[g₀.val].2=true:=by
    obtain ⟨v,hv,hg'⟩:=(ProjectedTerminalWire.tail_gates h.terminal.passes).2.2.2.2
    have he₀:is[110]? = some g₀:=by
      have he₁:(is.drop 110)[0]? = some g₀:=by rw [he]; rfl
      simpa using he₁
    rw [ha,answers,List.getElem?_map,he₀,Option.map_some] at hv
    exact (Option.some.inj hv).symm ▸ hg'
  rw [←List.getElem?_drop,he] at hg
  interval_cases j
  · have he₁:g₀=g:=Option.some.inj hg
    subst g
    exact .inl hg₀
  · have he₁:g₁=g:=Option.some.inj hg
    subst g
    have hq:L[g₁.val].1=rustKey L[g₀.val].2 []:=h₁.2.1
    have hb:previous L[g₁.val].1=L[g₀.val].2:=by
      rw [hq]
      exact previous_rust _ (chain_select (by rw [rust_size]; decide +kernel))
    have hr:history L L[g₁.val].2 [g₁,g₀]:=⟨rfl,hb.symm,trivial⟩
    have hlt:g₀.val < g₁.val :=
      (List.pairwise_cons.mp (history_before hc hr)).1 _ (by simp)
    have hm:L[g₀.val]∈L.take g₁.val:=by
      have hl':g₀.val < (L.take g₁.val).length:=by rw [List.length_take]; exact lt_min hlt g₀.isLt
      simpa only [List.getElem_take] using List.getElem_mem hl'
    exact .inr ⟨1,le_rfl,le_rfl,L[g₀.val],hm,hg₀,by simpa [rustKey] using hq⟩
theorem ps_at {i:Fin 9} {g:Fin L.length}
    (ha:o.terminalDraws=answers L is) (hg:is[110+i.val/5]? = some g) :
    (ps o)[i.val]'(by simp [ps])=drawPosAt 2 (i.val % 5) L[g.val].2:=by
  have hpos:ProjectedTerminalWire.tailDraws o.terminalDraws ⟨i.val/5,by omega⟩ =
      ProjectedSampling.low L[g.val].2:=by
    rw [ProjectedTerminalWire.tailDraws,ha]
    simp only [Lvm6.Whir.gv,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_drop,answers,hg,Option.map_some,Option.getD_some]
  simp only [ps,List.getElem_ofFn]
  change Whir.e2Nat (ProjectedTerminalWire.tailDraws o.terminalDraws ⟨i.val/5,by omega⟩) /
    (2^22)^(i.val%5) % 2^22=_
  rw [hpos]
  rfl
theorem early (h:ParsedLog L pub prev packet o) (hc : ¬ProjectedTranscript.Bad L)
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f)
    (ha:o.terminalDraws=answers L is)
    {i:Fin 9} {g:Fin L.length} (hg:is[110+i.val/5]? = some g)
    (hr : ¬Retro L) :
    Early L g.val o.core.samples.root ((ps o)[i.val]'(by simp [ps])):=by
  let p:=(ps o)[i.val]'(by simp [ps])
  intro d hd _ t et hgt htl he isInt bw hm hb hin
  have hj:i.val/5 < 2:=by omega
  have he':(L.take t)[g.val]? = some L[g.val]:=by
    rw [List.getElem?_take,ite_eq_left hgt,List.getElem?_eq_getElem g.isLt]
  have hp:isPassingDraw 2 d (p / 2^(22-d)) (L.take t) g.val:=by
    rw [isPassingDraw,he']
    have hu:(L.take t).take g.val=L.take g.val:=by rw [List.take_take,min_eq_left hgt.le]
    rw [hu]
    exact ⟨⟨i.val % 5,Nat.mod_lt _ (by decide:0 < 5),by rw [show p=_ from ps_at ha hg]; rfl⟩,
      pass_choice h hc ht ha hj hg⟩
  apply hr
  refine ⟨t,htl,?_⟩
  rw [he]
  change later (L.take t) et.1 et.2
  rw [later,hm]
  refine ⟨hd,hb,Finset.mem_biUnion.mpr ⟨g.val,Finset.mem_filter.mpr ⟨?_,hp⟩,?_⟩⟩
  · rw [Finset.mem_range,List.length_take,min_eq_left htl.le]
    exact hgt
  · rw [List.take_take,min_eq_left hgt.le,reconstruct h hc ht hj hg hgt]
    exact hin
end
end Lvm6.ProjectedRetro
end

-- ProjectedTerminalDates.lean
section
namespace Lvm6.ProjectedTerminalDates
open Lvm6.ProjectedTerminalSnap
open LeanVM.Parameters Lvm6.Whir Lvm6.Params17BS
open LeanVM.Protocol.Compile (Ev WellShaped commits)
open RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open Lvm6.ProjectedTerminalWire Lvm6.ProjectedTerminalSpec
open Lvm6.ProjectedParser ProjectedTranscript
open scoped Classical
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {L:Log} {root:Digest} {gj pos:ℕ}
variable {pub:Public} {prev:Digest} {o:Opening} {packet:ByteArray}
theorem dates (h:ParsedLog L pub prev packet o) (hb : ¬ProjectedTranscript.Bad L)
    {f:Digest} {is:List (Fin L.length)}
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f) :
    ∃ j:Fin L.length,Frozen L o.core.samples.root j.val ∧
      (∃ d,L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList)) ∧
      ∀ g∈is,j < g:=by
  obtain ⟨d,r,_,hs,ho⟩:=h.core.stage
  obtain ⟨js,hjs,_⟩:=hs.tape
  obtain ⟨ys,_,hy⟩:=ho.path _ (terminal_history hs.size hjs)
  have hx:=history_append hy ht (by
    intro p hp
    apply List.mem_append_right
    rw [← tail_lengths o.core.suffix]
    exact List.mem_map_of_mem hp)
  have horder:=(List.pairwise_append.mp (history_before hb hx)).2.2
  cases js with
  | nil => exact False.elim hjs
  | cons j js =>
    have he:L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList):=hjs.1
    exact ⟨j,freeze hb he,⟨d,he⟩,fun g hg => horder g (List.mem_reverse.mpr hg) j
      (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_cons_self ..)))⟩
theorem position_at (h:ParsedLog L pub prev packet o) {i:ℕ} (hi:i < 9) :
    (o.terminalRows[i]'(by rw [h.paths.size]; exact hi)).position =
      (ps o)[i]'(by simp [ps,hi]):=by
  have he:o.terminalRows.map CompactB.Prefix.position=ps o:=tail_positions h.terminal h.paths
  have hlen:i < (o.terminalRows.map CompactB.Prefix.position).length:=by
    rw [List.length_map,h.paths.size]
    exact hi
  have hh:=congrArg (fun xs:List ℕ => xs[i]?) he
  simp only [List.getElem?_eq_getElem hlen,List.getElem_map,
    List.getElem?_eq_getElem (show i < (ps o).length by simp [ps,hi]),Option.some.injEq] at hh
  exact hh
theorem position_lt (o:Opening) {i:ℕ} (hi:i < (ps o).length) :
    (ps o)[i] < 2^22:=by
  have hx : ∀ f:Fin 9→Fin (2^22),∀ h:i < (List.ofFn fun z => (f z).val).length,
      (List.ofFn fun z => (f z).val)[i] < 2^22:=by
    intro f hi
    rw [List.getElem_ofFn]
    exact Fin.isLt _
  exact hx ((PQ.CNPD2.V2 PQ.BLD.bFmt).pos (tailDraws o.terminalDraws)) hi
structure Dates (L:Log) (o:Opening) (j g₀ g₁:ℕ):Prop where
  frozen:Frozen L o.core.samples.root j
  earlier:j≤g₀
  later:g₀ < g₁
  len:g₁ < L.length
  draw₀ : ∀ e,L[g₀]? = some e→mchgMeta e.1=none
  draw₁ : ∀ e,L[g₁]? = some e→mchgMeta e.1=none
  early : ∀ i:Fin 9,Early L (if i.val < 5 then g₀ else g₁)
    o.core.samples.root ((ps o)[i.val]'(by simp [ps]))
theorem answer_mem {S:Scheme} (hs:LastLayout S)
    (h:ParsedLog L pub prev packet o) (ht : ¬BadTop L) {j g₀ g₁:ℕ}
    (hh:Dates L o j g₀ g₁) {pre:List Ev}
    (hc:(commits pre)[2]? = some (22,32,canonical S L o.core.samples.root j)) :
    AnsOK pre [snapshot S (L.take g₀) o.core.samples.root j,
      snapshot S (L.take g₁) o.core.samples.root j] 2 (ps o) (rows o):=by
  refine ⟨22,32,_,hc,by simp [ps,rows,h.paths.size],?_⟩
  intro i hi
  have hi':i < 9:=by simpa [ps] using hi
  have hi'':i < o.terminalRows.length:=by rwa [h.paths.size]
  obtain ⟨he,hp⟩:=h.paths.auth _ (List.getElem_mem hi'')
  have hx:=hh.early ⟨i,hi'⟩
  have hp':=position_lt o hi
  rw [← position_at h hi'] at hx hp' ⊢
  have hi₁:i < (rows o).length:=by simpa [rows] using hi''
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi₁]
  simp only [Option.getD_some,rows,List.getElem_map]
  by_cases hk:i < 5
  · rw [show i / mchgDrawC 2=0 from Nat.div_eq_of_lt hk]
    rw [ite_eq_left hk] at hx
    exact row_mem hs (hh.frozen.mono hh.earlier) hh.draw₀ ht hx hp' he hp j
  · rw [show i / mchgDrawC 2=1 by change i / 5=1; omega]
    rw [ite_eq_right hk] at hx
    exact row_mem hs (hh.frozen.mono (hh.earlier.trans hh.later.le)) hh.draw₁ ht hx hp' he hp j
theorem raw_dates (h:ParsedLog L pub prev packet o) (hb : ¬ProjectedTranscript.Bad L)
    {f:Digest} {is:List (Fin L.length)}
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is f)
    (hr : ∀ (i:Fin 9) (g:Fin L.length),is[110+i.val/5]? = some g →
      Early L g.val o.core.samples.root ((ps o)[i.val]'(by simp [ps]))) :
    ∃ j g₀ g₁:Fin L.length,
      (∃ d,L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList)) ∧
      is[110]? = some g₀∧is[111]? = some g₁∧Dates L o j.val g₀.val g₁.val:=by
  obtain ⟨j,hf,he,hj⟩:=dates h hb ht
  obtain ⟨g₀,hg₀,hs₀⟩:=ProjectedRetro.path ht (0:Fin 9)
  obtain ⟨g₁,hg₁,hs₁⟩:=ProjectedRetro.path ht (5:Fin 9)
  change is[110]? = some g₀ at hg₀
  change is[111]? = some g₁ at hg₁
  have h₀:=List.getElem?_eq_some_iff.mp hg₀
  have h₁:=List.getElem?_eq_some_iff.mp hg₁
  have hp:history L f is.reverse:=by
    have hu:=history_append (is:=[]) (L:=L) (d:=o.core.second.carry.draw)
      (by trivial) ht (by
        intro p hmem
        apply List.mem_append_right
        rw [← tail_lengths o.core.suffix]
        exact List.mem_map_of_mem hmem)
    simpa only [List.append_nil] using hu
  have ho:is.Pairwise (· < ·):=List.pairwise_reverse.mp (history_before hb hp)
  have hlt:=List.pairwise_iff_getElem.mp ho 110 111 h₀.1 h₁.1 (by decide)
  rw [h₀.2,h₁.2] at hlt
  refine ⟨j,g₀,g₁,he,hg₀,hg₁,hf,(hj _ (List.mem_of_getElem? hg₀)).le,hlt,g₁.isLt,?_,?_,?_⟩
  · intro e hge
    rw [List.getElem?_eq_getElem g₀.isLt] at hge
    rw [← Option.some.inj hge]
    exact chain_meta hs₀
  · intro e hge
    rw [List.getElem?_eq_getElem g₁.isLt] at hge
    rw [← Option.some.inj hge]
    exact chain_meta hs₁
  · intro i
    by_cases h5:i.val < 5
    · rw [ite_eq_left h5]
      exact hr i g₀ (by rw [Nat.div_eq_of_lt h5]; exact hg₀)
    · rw [ite_eq_right h5]
      exact hr i g₁ (by rw [show i.val/5=1 by omega]; exact hg₁)
theorem dates_of_clean (h:ParsedLog L pub prev packet o)
    (hb : ¬ProjectedTranscript.Bad L) (hr : ¬ProjectedRetro.Retro L) :
    ∃ j g₀ g₁:Fin L.length,
      (∃ d,L[j.val].1=rustKey d (pqDomain ++ o.core.samples.root.toList)) ∧
      Dates L o j.val g₀.val g₁.val:=by
  obtain ⟨f,is,ht,ha⟩:=h.terminal.tape
  obtain ⟨j,g₀,g₁,hj,_,_,hd⟩:=raw_dates h hb ht (fun i _ hg =>
    ProjectedRetro.early (i:=i) h hb ht ha hg hr)
  exact ⟨j,g₀,g₁,hj,hd⟩
open ProjectedTerminal Lvm Lvm6.Whir.PQ
open scoped NNReal
def headEvents (S:Scheme) (L:Log) (j:ℕ) (s:Samples) :=
  events (canonical S L s.root j) (headerBytes s) (tape s)
def start (S:Scheme) (L:Log) (j:ℕ) (s:Samples) (base:List Ev) :=
  base ++ headEvents S L j s
theorem start_commit (S:Scheme) (L:Log) (j:ℕ) (s:Samples) {base:List Ev}
    (hc:(commits base).length=2) :
    (commits (start S L j s base))[2]? = some (22,32,canonical S L s.root j):=by
  rw [start,headEvents,ProjectedTerminalPrep.header_commits,
    List.getElem?_append_right hc.le,hc,Nat.sub_self]
  rfl
def budget (S:Scheme) (L:Log) (j:ℕ) (s:Samples) :=
  rootAmb S L (caps s.root) (cuts j)
def opening (S:Scheme) (L:Log) (j g₀ g₁:ℕ) (s:Samples) :=
  [snapshot S (L.take g₀) s.root j,snapshot S (L.take g₁) s.root j]
def headerValue (S:Scheme) (L:Log) (j:ℕ) (s:Samples) (base:List Ev) :=
  let es:=headEvents S L j s
  potential headerFamily (budget S L j s) base es (trail es)
theorem header_paid (S:Scheme) (h:ParsedLog L pub prev packet o)
    (j:ℕ) (base:List Ev) :
    headerPost (replies o.core.samples) (start S L j o.core.samples base) ∨
    headerValue S L j o.core.samples base=1:=by
  obtain ⟨d,r,_,hs,_⟩:=h.core.stage
  exact header_end _ base (wellShaped_wordOfMchg S (L.take j) 2 (ci o.core.samples.root)) hs
theorem suffix_accepted {S:Scheme} (hs:LastLayout S)
    (h:ParsedLog L pub prev packet o) (ht : ¬BadTop L) {j g₀ g₁:ℕ}
    (hd:Dates L o j g₀ g₁) {base:List Ev} (hbase:(commits base).length=2)
    {a:WireRows} {ys:ℕ→FE2} {b:ℕ} (hc:check o a ys b=true)
    (hh:headerPost (replies o.core.samples) (start S L j o.core.samples base))
    (hb:o.core.second.carry.draw∉wireBad o.core.samples
      (start S L j o.core.samples base) a ys b) :
    let pre:=start S L j o.core.samples base
    let R:=suffixFamily o.core.samples pre a ys b pre.length o.core.second.carry.draw
      hh (wire_gate h.core) hb
    Readout (ProjectedTerminalWire.word pre) (gv (replies o.core.samples).1)
      (replies o.core.samples).2 a ys b pre.length (pre ++ suffixEvents o) ∨
    potential R (budget S L j o.core.samples) pre (suffixEvents o)
      (opening S L j g₀ g₁ o.core.samples)=1:=by
  have hd':=start_commit S L j o.core.samples hbase
  have h₀:=snapshot_at hs hd.earlier (hd.later.le.trans hd.len.le) hd.frozen hd'
  have h₁:=snapshot_at hs (hd.earlier.trans hd.later.le) hd.len.le hd.frozen hd'
  exact suffix_end h hc hh hb h₀ h₁ (answer_mem hs h ht hd hd')
end
end Lvm6.ProjectedTerminalDates
end
