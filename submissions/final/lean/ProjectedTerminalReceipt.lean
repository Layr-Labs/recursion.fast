import ProjectedTerminalDates
namespace Lvm6.ProjectedTerminalReceipt
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open RecursionFast Lvm.FS Lvm.Bip ProjectedTranscript
open scoped Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
variable {S:Scheme} {P L:Log} {q:ByteArray} {a:Digest}
structure Label (S:Scheme) (P:Log) where
  root:Digest
  j:ℕ
  hj:j≤P.length
  frozen:Frozen P root j
namespace Label
variable (R:Label S P)
def θ (L:Log):=rootAmb S L (caps R.root) (cuts R.j)
def ok (L:Log):Prop:=Frozen L R.root R.j
theorem initial:R.ok P:=R.frozen
theorem caps_at (hs:LastLayout S) (hP:P <+: L) (hf:R.ok L) :
    CapsMchgOK S L (caps R.root) (cuts R.j) :=
  caps_ok hs (R.hj.trans hP.length_le) hf
theorem extend (hP:P <+: L) (hf:R.ok L) (hm:mchgMeta q=none) :
    R.ok (L ++ [(q,a)]):=by
  intro e he hx ht
  rw [List.take_append_of_le_length (R.hj.trans hP.length_le)]
  rcases List.mem_append.mp he with he|he
  · exact hf e he hx ht
  · obtain rfl:=List.mem_singleton.mp he
    obtain ⟨_,_,_,_,ht⟩:=ht
    change mchgMeta q=_ at ht
    rw [hm] at ht
    contradiction
theorem shrink (hP:P <+: L) (hf:R.ok (L ++ [(q,a)])):R.ok L:=by
  intro e he hx ht
  have hv:=hf e (List.mem_append_left _ he) hx ht
  rwa [List.take_append_of_le_length (R.hj.trans hP.length_le)] at hv
theorem unchanged (hs:LastLayout S) (hP:P <+: L) (hf:R.ok L)
    (hm:mchgMeta q=none):R.θ (L ++ [(q,a)])=R.θ L :=
  rootAmb_snoc_eq_of_none S (R.caps_at hs hP hf) hm
def ratio (L L':Log):=(mchgM (R.θ L') / mchgM (R.θ L)).toNNReal
end Label
structure Cursor where
  l:List Ev
  σs:List Snap
  anchor:Digest
def push (t:Cursor) (σ:Snap) (a:Digest):Cursor :=
  ⟨t.l ++ [Ev.sample (chalOf a)],t.σs ++ [σ],a⟩
structure Group where
  α:Type
  p:VerifierProgram α
  pre:List Ev→Prop
  post:α→List Ev→Prop
  family:ASpecFam p pre post εIB_enn
  base:List Ev
  l:List Ev
  snap:Log→Snap
namespace Group
variable (G:Group)
def price (θ:Amb) (t:Cursor):=potential G.family θ G.base t.l t.σs
def eligible (θ:Amb) (L:Log) (t:Cursor):Prop :=
  (∃ k,G.p.after t.l=some (.sample k))∧AReachθ θ G.p G.base [] t.l t.σs ∧
    SnapOKθ θ (G.base ++ t.l) (G.snap L)
def start (θ:Amb) (P:Log):Prop :=
  G.eligible θ P ⟨G.l,[],default⟩∧G.l≠[]∧EndsMove G.l∧(G.family.S θ).D G.base G.l []
def first (P:Log) (a:Digest):=push ⟨G.l,[],default⟩ (G.snap P) a
def next (θ:Amb) (L:Log) (t:Cursor) (q:ByteArray) (a:Digest):Cursor :=
  if q=rustKey t.anchor []∧G.eligible θ L t then push t (G.snap L) a else t
theorem draw {θ:Amb} {t:Cursor} (h:G.eligible θ L t) :
    ∑ a:Digest,G.price θ (push t (G.snap L) a)≤2^256 * G.price θ t:=by
  obtain ⟨⟨k,hk⟩,hr,hs⟩:=h
  exact draw_price G.family _ hr hk hs
theorem draw_initial {θ:Amb} (h:G.start θ P) :
    ∑ a:Digest,G.price θ (G.first P a) ≤
      2^256 * (εIB + (mchgX θ).toNNReal) :=
  (G.draw h.1).trans (mul_le_mul_of_nonneg_left
    (group_price G.family h.1.2.1 h.2.1 h.2.2.1 h.2.2.2) zero_le)
theorem draw_next (θ:Amb) (L:Log) (t:Cursor) (q:ByteArray) :
    ∑ a:Digest,G.price θ (G.next θ L t q a)≤2^256 * G.price θ t:=by
  by_cases h:q=rustKey t.anchor []∧G.eligible θ L t
  · simp only [next,ite_eq_left h]
    exact G.draw h.2
  · simp only [next,ite_eq_right h,Finset.sum_const,Finset.card_univ,
      fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,le_refl]
theorem not_next (θ:Amb) (L:Log) (t:Cursor) (hq:select q ≠ .chain) :
    G.next θ L t q a=t:=by
  refine ite_eq_right ?_
  rintro ⟨rfl,_⟩
  exact hq (rust_roles _ (by simp))
end Group
namespace Group
variable (G:Group) (R:Label S P) (d:Digest)
def step (s:Log × Cursor) (e:ByteArray × Digest):Log × Cursor :=
  (s.1 ++ [e],G.next (R.θ s.1) s.1 s.2 e.1 e.2)
theorem scan_log (s:Log × Cursor) (xs:Log) :
    (xs.foldl (G.step R) s).1=s.1 ++ xs:=by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,step]
    simp
def scan (L:Log) :=
  ((L.drop (P.length+1)).foldl (G.step R) (L.take (P.length+1),G.first P d)).2
theorem scan_initial (q:ByteArray) :
    G.scan R d (P ++ [(q,d)])=G.first P d:=by
  rw [scan,show P.length+1=(P ++ [(q,d)]).length by simp,List.drop_length]
  rfl
theorem scan_step (hl:P.length < L.length) (q:ByteArray) (a:Digest) :
    G.scan R d (L ++ [(q,a)]) =
      G.next (R.θ L) L (G.scan R d L) q a:=by
  unfold scan
  rw [List.take_append_of_le_length hl,List.drop_append_of_le_length hl,
    List.foldl_append,List.foldl_cons,List.foldl_nil,step,scan_log,List.take_append_drop]
def cost (L:Log):ℝ≥0 :=
  if R.ok L∧G.start (R.θ P) P then G.price (R.θ L) (G.scan R d L) else 0
theorem cost_birth (hs:LastLayout S) (hb : ¬ProjectedTranscript.Bad P)
    (hq:select q = .chain) :
    ∑ d:Digest,G.cost R d (P ++ [(q,d)])≤2^256 * (εIB + (mchgX (ambOfLog P)).toNNReal):=by
  have hθ:=price_amb hs R.hj R.frozen hb
  by_cases hp:G.start (R.θ P) P
  · have h₁ (d:Digest):G.cost R d (P ++ [(q,d)])=G.price (R.θ P) (G.first P d):=by
      have hh:=(List.prefix_refl P)
      rw [cost,ite_eq_left ⟨R.extend hh R.initial (chain_meta hq),hp⟩,
        R.unchanged hs hh R.initial (chain_meta hq),scan_initial]
    simp only [h₁]
    exact (G.draw_initial hp).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (ENNReal.toNNReal_mono (mchgX_ne_top _) (mchgX_mono hθ)) _) zero_le)
  · simp [cost,hp]
theorem cost_chain (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q = .chain) :
    ∑ a:Digest,G.cost R d (L ++ [(q,a)])≤2^256 * G.cost R d L:=by
  by_cases hp:R.ok L∧G.start (R.θ P) P
  · have h₁ (a:Digest):G.cost R d (L ++ [(q,a)]) =
        G.price (R.θ L) (G.next (R.θ L) L (G.scan R d L) q a):=by
      rw [cost,ite_eq_left ⟨R.extend hP hp.1 (chain_meta hq),hp.2⟩,
        R.unchanged hs hP hp.1 (chain_meta hq),scan_step _ _ _ hl]
    simp only [h₁]
    rw [cost,ite_eq_left hp]
    exact G.draw_next _ _ _ _
  · have hn (a:Digest) : ¬(R.ok (L ++ [(q,a)])∧G.start (R.θ P) P) :=
      fun h => hp ⟨R.shrink hP h.1,h.2⟩
    simp [cost,hp,hn]
theorem cost_inert (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q ≠ .chain) (hm:mchgMeta q=none) (a:Digest) :
    G.cost R d (L ++ [(q,a)])=G.cost R d L:=by
  have he:R.ok (L ++ [(q,a)])↔R.ok L:=⟨R.shrink hP,fun hf => R.extend hP hf hm⟩
  rw [cost,cost,he]
  split
  · rename_i h
    rw [R.unchanged hs hP h.1 hm,scan_step _ _ _ hl,not_next _ _ _ _ hq]
  · rfl
theorem cost_raise (hs:LastLayout S) (hP:P <+: L) (hl:P.length < L.length)
    (hq:select q ≠ .chain) (a:Digest) :
    G.cost R d (L ++ [(q,a)])≤G.cost R d L * R.ratio L (L ++ [(q,a)]):=by
  by_cases hx:R.ok (L ++ [(q,a)])∧G.start (R.θ P) P
  · have hy:=R.shrink hP hx.1
    rw [cost,cost,ite_eq_left hx,ite_eq_left ⟨hy,hx.2⟩,scan_step _ _ _ hl,
      not_next _ _ _ _ hq,mul_comm]
    exact raised_price G.family (rootAmb_mono S (R.caps_at hs hP hy))
  · rw [cost,ite_eq_right hx]
    exact zero_le
end Group
end
end Lvm6.ProjectedTerminalReceipt
