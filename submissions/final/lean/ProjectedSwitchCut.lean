import ProjectedSetupCharge
import ProjectedSwitchReceipts

-- ProjectedSwitchAvailability.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open ProjectedSetup (Ready Both address stage row blocks)
open Quad.Pending
def logged (a:Stage) (P:Log) (j:ℕ):Prop :=
  ∀ b < setupCount a,lookup P (setupKey a j b)≠none
def loggedSites (a:Stage) (P:Log):Finset (Fin a.n) :=
  univ.filter fun i => logged a P i.val
theorem mem_logged {a:Stage} {P:Log} {i:Fin a.n} :
    i∈loggedSites a P↔logged a P i.val:=by
  simp only [loggedSites,mem_filter,mem_univ,true_and]
variable {P T:Log} {t:Both} {root d:Digest} {a:Stage} {v:OpenRow}
theorem logged_mono (T:Log) :
    loggedSites a P ⊆ loggedSites a (P ++ T):=by
  intro i hi
  refine mem_logged.mpr fun b hb => ?_
  have he:=mem_logged.mp hi b hb
  unfold lookup at *
  rw [List.find?_append]
  cases hh:P.find? _ with
  | none => exact False.elim (he hh)
  | some => simp
theorem earlier_blocks (h : ¬Bad (P ++ T)) (hr:Ready t (P ++ T))
    (s:ProjectedSetup.Site) (hi:v.index=row s)
    (hv:LeafLog (P ++ T) (stage s) v)
    (he:(leafKey (stage s) v.index v.setup v.body,d)∈P) :
    ∀ i∈blocks s,lookup P (address i)≠none:=by
  obtain ⟨P₀,T₀,h₀⟩:=List.mem_iff_append.mp he
  intro i hm
  have hl:=hr.logged (P:=P₀) (S:=T₀ ++ T) s hi hv (d:=d)
    (by simp only [h₀,List.append_assoc,List.cons_append,List.nil_append]) i hm
  have hp:(address i,t i)∈P:=by rw [h₀]; exact List.mem_append_left _ hl
  rw [lookup_mem (clean_prefix h) hp]
  exact Option.some_ne_none _
theorem named_logged (h : ¬Bad (P ++ T)) (hr:Ready t (P ++ T))
    (hv:LeafLog (P ++ T) a v)
    (he:named P a root (height a) v.index (leafKey a v.index v.setup v.body,d))
    (i:Fin a.n) (hi:i.val=v.index) :
    i∈loggedSites a P:=by
  refine mem_logged.mpr fun b hb => ?_
  cases a with
  | outer =>
    let j:ProjectedSetup.O:=i
    have hu:=earlier_blocks h hr (.inl j) hi.symm hv (named_mem he)
    change b < 3 at hb
    interval_cases b
    · exact hu (.inl (j,0)) (by simp [blocks])
    · exact hu (.inl (j,1)) (by simp [blocks])
    · exact hu (.inl (j,2)) (by simp [blocks])
  | middle =>
    let j:ProjectedSetup.M:=i
    have hu:=earlier_blocks h hr (.inr j) hi.symm hv (named_mem he)
    change b < 1 at hb
    have:b=0:=by omega
    subst b
    exact hu (.inr j) (by simp [blocks])
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchCut.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open ProjectedSetup (Ready Both address stage row blocks)
open Quad.Pending
variable {P T:Log} {t:Both} {root d:Digest} {a:Stage} {v:OpenRow}
def upTo (P:Log) (root:Digest):=P.take (P.idxOf (prevKey P root,root))
theorem upTo_prefix (P:Log) (root:Digest):upTo P root <+: P :=
  ⟨_,List.take_append_drop ..⟩
theorem upTo_eq (h : ¬Bad (P ++ T)) (hr:present P root) :
    upTo (P ++ T) root=upTo P root:=by
  obtain ⟨⟨q,d⟩,he,hd⟩:=hr
  change d=root at hd
  subst d
  rw [upTo,upTo,prevKey_eq h (List.mem_append_left T he),prevKey_eq (clean_prefix h) he,
    List.idxOf_append_of_mem he,List.take_append_of_le_length (List.idxOf_lt_length_of_mem he).le]
private theorem past_order {n j:ℕ} {e:Entry} (h : ¬Bad P)
    (hn:named P a root n j e) :
    P.idxOf e≤P.idxOf (prevKey P root,root) ∧
      (0 < n→P.idxOf e < P.idxOf (prevKey P root,root)):=by
  induction n generalizing j e with
  | zero =>
    rcases e with ⟨q,d⟩
    have he:d=root:=hn.2.2
    subst d
    rw [prevKey_eq h hn.2.1]
    exact ⟨le_rfl,fun hf => False.elim (Nat.lt_irrefl 0 hf)⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩:=hn
    have hl:=lt_of_lt_of_le he.2.2.2.1 (ih hp).1
    exact ⟨hl.le,fun _ => hl⟩
theorem named_prior {j:ℕ} {e:Entry} (h : ¬Bad P)
    (hn:named P a root (height a) j e):e∈upTo P root:=by
  have ht:=(past_order h hn).2 (by cases a <;> decide)
  have hm:=List.idxOf_lt_length_of_mem (named_mem hn)
  unfold upTo
  have hl:P.idxOf e < (P.take (P.idxOf (prevKey P root,root))).length:=by rw [List.length_take]; omega
  have he:=List.getElem_mem hl
  rw [List.getElem_take,List.getElem_idxOf] at he
  exact he
theorem before_setup (h : ¬Bad (P ++ T)) (hr:Ready t (P ++ T))
    (s:ProjectedSetup.Site) (hi:v.index=row s)
    (hv:LeafLog (P ++ T) (stage s) v)
    (he:(leafKey (stage s) v.index v.setup v.body,d)∈upTo P root) :
    ∀ i∈blocks s,lookup (upTo P root) (address i)≠none:=by
  obtain ⟨tail,hp⟩:=upTo_prefix P root
  have eq:P ++ T=upTo P root ++ (tail ++ T):=by rw [← List.append_assoc,hp]
  exact earlier_blocks (T:=tail ++ T) (eq ▸ h) (eq ▸ hr) s hi (eq ▸ hv) he
theorem before_root (h : ¬Bad (P ++ T)) (hr:Ready t (P ++ T))
    (hv:LeafLog (P ++ T) a v)
    (he:named P a root (height a) v.index (leafKey a v.index v.setup v.body,d))
    (i:Fin a.n) (hi:i.val=v.index) :
    i∈loggedSites a (upTo P root):=by
  refine mem_logged.mpr fun b hb => ?_
  cases a with
  | outer =>
    let j:ProjectedSetup.O:=i
    have hu:=before_setup h hr (.inl j) hi.symm hv (named_prior (clean_prefix h) he)
    change b < 3 at hb
    interval_cases b
    · exact hu (.inl (j,0)) (by simp [blocks])
    · exact hu (.inl (j,1)) (by simp [blocks])
    · exact hu (.inl (j,2)) (by simp [blocks])
  | middle =>
    let j:ProjectedSetup.M:=i
    have hu:=before_setup h hr (.inr j) hi.symm hv (named_prior (clean_prefix h) he)
    change b < 1 at hb
    have:b=0:=by omega
    subst b
    exact hu (.inr j) (by simp [blocks])
end
end Lvm6.ProjectedSwitch
end
