import OpeningTrace76Hits
import OpeningTrace76Draw
import OpeningTrace76Run
section
section ScopeRecoveredRetro
namespace Packed674.Opening76Bank
open Opening76Ledger
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000
abbrev Roots := Layer → Log → ByteArray → Digest
def target (roots : Roots) (l : Layer) : _root_.Trial.Entry.Opening.Trace.Late.Target := fun L i j =>
  if hj : j < L.length then
    let pre := L.take j
    let root := roots l pre L[j].1
    canonical l (frozenPrefix pre root) root i
  else none
variable (roots : Roots)
def charge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ _root_.Trial.Entry.Opening.Trace.Late.band (tree k) then
        satisfying fun a => trimMchg (width (tree k) i) a ∈ _root_.Trial.Entry.Opening.Trace.Late.pool (tree k) (target roots (tree k)) L i
      else ∅
    else ∅
  | none => ∅
def retro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge roots (L.take t) L[t].1
variable {L pre tail : Log} {q : ByteArray} {a : Digest}
theorem retro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge roots pre q) : retro roots L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]
theorem retro_last (safe : ¬retro roots L) (bad : retro roots (L ++ [(q,a)])) : a ∈ charge roots L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem
theorem retro_bound (safe : ¬retro roots L) :
    ((satisfying fun a => retro roots (L ++ [(q,a)])).card : ℝ≥0) ≤ ((charge roots L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => retro_last roots safe ((mem_satisfying _ a).mp ha))
end
end Packed674.Opening76Bank
end ScopeRecoveredRetro
section ScopeRecoveredRetroLaw
namespace Packed674.Opening76Bank
open Opening76Ledger
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 7000
theorem retro_law (roots : Roots) : Opening76Ledger.RetroLaw (retro roots) where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (retro_bound roots safe).trans ?_
    unfold charge Opening76Ledger.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          simpa only [Nat.cast_ofNat] using
            (_root_.Trial.Entry.Opening.Trace.Late.pool_rate (L := L) (target roots (tree ⟨t,h.1⟩)) hi)
        next => simp
      next => simp
end
end Packed674.Opening76Bank
end ScopeRecoveredRetroLaw
end
section
namespace Packed674.Opening76Bank
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace _root_.Trial.Entry.Opening.Trace.Auth
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {l : Layer} {L pre tail : Log} {q : ByteArray} {a root : Digest} {i : Nat}
    {c : Wire.Cursor} {roots : Roots}
theorem request_ne (node : NodeRequest l i q) (c : Wire.Cursor) : q ≠ request c := by
  have sm : (request c).size ≤ 40 := by
    rw [request,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
    omega
  have len : IsMerkleSize q.size := by
    rcases node with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
    · exact .inl (pair_length l i x y)
    · right
      rw [ByteArray.size_append,len,show (header l i).size = 5 by simp [header,ByteArray.size]]
      cases l <;> decide
  intro eq
  rw [eq] at len
  exact (Nat.not_lt_of_ge sm) len.gt_request
theorem charged (pos : 0 < i) (hi : i < 2*sites l) (node : NodeRequest l i q)
    (short : width l i < 31)
    (mem : trimMchg (width l i) a ∈ _root_.Trial.Entry.Opening.Trace.Late.pool l (target roots l) L i) : a ∈ charge roots L q := by
  have add : 2^i.log2 + offset i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : l.idx < 3 := by cases l <;> decide
  have tree_eq : tree ⟨l.idx,idx⟩ = l := by cases l <;> rfl
  have band := _root_.Trial.Entry.Opening.Trace.Late.band_mem pos hi short
  unfold charge
  rw [classify_request pos hi node,node_width]
  simp only [dite_eq_left (show l.idx < 3 ∧ width l i < 31 from ⟨idx,short⟩),
    tree_eq,add,ite_eq_left band,mem_satisfying]
  exact mem
theorem admit_late {d : Digest} (safe : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L) (cap : L.length ≤ logCap)
    (log : L = (pre ++ [(request c,d)]) ++ tail) (paid : Wire.ticket d < _root_.Trial.Entry.Opening.ticket l)
    (rootEq : roots l pre (request c) = root)
    (pos : 0 < i) (hi : i < 2*sites l) (node : NodeRequest l i q)
    (mem : (q,a) ∈ L) (absent : (q,a) ∉ pre) (short : width l i < 31)
    (key : canonical l (frozenPrefix pre root) root i = some (trimMchg (width l i) a)) :
    retro roots L := by
  rw [log] at mem
  have inside : (q,a) ∈ tail := (List.mem_append.mp mem).resolve_left fun h =>
    (List.mem_append.mp h).elim absent fun hh =>
      request_ne node c (Prod.mk.inj (List.mem_singleton.mp hh)).1
  obtain ⟨us,vs,ey⟩ := List.append_of_mem inside
  let before := (pre ++ [(request c,d)]) ++ us
  have eq : L = (before ++ [(q,a)]) ++ vs := by simp [log,ey,before]
  have present : (request c,d) ∈ before := by simp [before]
  refine retro_of_charge roots eq (List.ne_nil_of_mem present) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ss : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad before := fun bad => safe (eq.symm ▸ _root_.Trial.Entry.Opening.Trace.Late.bad_mono bad)
  have size : before.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  have hj : pre.length < before.length := by simp [before]
  have atIdx : before[pre.length] = (request c,d) := by simp [before]
  refine _root_.Trial.Entry.Opening.Trace.Late.posted ss size hj (by rw [atIdx]; exact paid) ?_
  have split : before.take pre.length = pre := by simp [before]
  rw [target,dite_eq_left hj]
  dsimp only
  rw [atIdx,split]
  simpa only [rootEq] using key
theorem freeze {cutoff : Nat} {d : Digest} (clean : ¬FullBad L) (safe : ¬_root_.Trial.Entry.Opening.Trace.Late.Bad L)
    (cap : L.length ≤ logCap) (log : L = (pre ++ [(request c,d)]) ++ tail)
    (paid : Wire.ticket d < _root_.Trial.Entry.Opening.ticket l) (rootEq : roots l pre (request c) = root)
    (frozen : frozenPrefix pre root = L.take cutoff) (le : cutoff ≤ pre.length)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (top : ¬ragBadTop28 L) (no : ¬retro roots L) :
    Frozen l root L cutoff (exceptions l pre) := by
  have sub : List.IsPrefix pre L := ⟨[(request c,d)] ++ tail, by rw [log,List.append_assoc]⟩
  refine ⟨early,fun p miss => ⟨?_,unique_cut le sub clean p.isLt miss root⟩⟩
  intro s j eq pos late
  obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top p.isLt miss eq pos late
  have hi : j < 2*sites l := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (leaf_range l p.val p.isLt).2
  rw [← frozen] at key
  exact no (admit_late safe cap log paid rootEq pos hi node mem absent short key)
end
end Packed674.Opening76Bank
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)
def nextFixed (s : State n (m+2)) (tail : ProbePath m (k+0)) (t : ChallengePair) :=
  bad D d tail (foldQ D t.1 t.2 s.word) (A+1)
def fixedWindow (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r : RoundData) : Finset (Fin (0*(m+2)+2) → E2) :=
  if h : prepared D d A s r (.step 0 c g tail : ProbePath (m+1) k) then
    window (combineFields (packProbes m 0))
      (transitionLoss (nextFixed D d A s tail) (loss D d A s r) h.choose)
  else ∅
theorem fixed_card (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r : RoundData) :
    (fixedWindow D d A c g tail s r).card * 2^128 ≤ (c+2+g)*(2^128)^(0*(m+2)+2) := by
  unfold fixedWindow
  split
  next h =>
    obtain ⟨good,reads⟩ := h.choose_spec
    change h.choose ∉ riskyStep D s.word A d (cutoff c) (nextFixed D d A s tail) (reserve g) at good
    refine combined_card _ _ _ (pack_inj m 0) (pack_card m 0).symm _ ?_
    have rate := transition_rate D s.word A d (cutoff c) (nextFixed D d A s tail) (reserve g)
      s.weight s.claim s.reject r good reads
    refine rate.trans (le_of_eq ?_)
    have eq : ((cutoff c : Nat) : ℝ≥0) / 2^256 = reserve (c+2) := by
      rw [cutoff,reserve,Nat.cast_mul,card_E2,Nat.cast_pow,Nat.cast_ofNat,
        div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,← pow_add]
    rw [eq,reserve,reserve,reserve,← add_div,← Nat.cast_add]
  next => simp
theorem fixed_clear (c g : Nat) (tail : ProbePath m (k+0)) (s : State n (m+2))
    (r r' : RoundData) (a b : FE2) (v : Fin (0*(m+2)+2) → E2)
    (pair : (a.toE2,b.toE2) = (v 0,v 1)) (fresh : List Check)
    (added : r'.cs = advance r.cs a b r.advice ++ fresh)
    (new : ∀ i, readIn fresh (packProbes m 0 (Fin.tail (Fin.tail v)) i))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.step 0 c g tail : ProbePath (m+1) k))
    (clear : v ∉ fixedWindow D d A c g tail s r) :
    safe D d (A+1-1) (shift D d A s r a b) r'.cs ∧
    prepared D d (A+1) (shift D d A s r a b) r' tail := by
  rw [fixedWindow,dite_eq_left ready,mem_window,combineFields,← pair] at clear
  obtain ⟨avoid,good⟩ := transition_clear _ _ _ _ _ clear
  constructor
  · rw [Nat.add_sub_cancel,added]
    exact safe_step D d A s r a b fresh inv avoid
  refine ⟨probeShift ready.choose (packProbes m 0 (Fin.tail (Fin.tail v))),good,?_⟩
  exact readAt_next (r := r) (r' := r') (z := ready.choose)
    (w := packProbes m 0 (Fin.tail (Fin.tail v))) added ready.choose_spec.2 new
end
end Trial.Entry.Opening.Trace
end
