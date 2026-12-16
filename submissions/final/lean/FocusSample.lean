import FocusAncestor
namespace Lvm6.FocusWire.Frozen
open Classical RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Lvm.Bip.FocusTail
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def Sample (P D : Log) (t p : ℕ) : Prop :=
  ∃ q a tail r, D = (q,a)::tail ∧ ¬ relevant q ∧
    r < Params17BS.mchgDrawC t ∧ Bip.drawPosAt t r a = p ∧
    (powOK6T (Focus.queryT.getD t 0) a = true ∨ follows t P q)

lemma sample_mem {P D : Log} {t p : ℕ} (ht : t < 3) (s : Sample P D t p)
    {root pin : Pins} (hl : (P ++ D).length ≤ logCap)
    (safe : ¬failed (pathLabel root) pin (P ++ D))
    {d : ℕ} (hd : d ≤ 26-t) (hp : p < 2^(26-t))
    {q : ByteArray} {a : Digest} (mem : (q,a) ∈ P ++ D) (hr : relevant q)
    (addr : (project (q,a)).address = ⟨t,d,p >>> (26-t-d)⟩)
    (low : bits t d < 224)
    (key : keyAt P t p (root (P ++ D.take 1) t) d = some (asWord (masked (bits t d) a))) :
    (q,a) ∈ P := by
  obtain ⟨g,b,tail,r,rfl,ng,hrange,pos,pass⟩ := s
  rcases List.mem_append.mp mem with old|later
  · exact old
  rcases List.mem_cons.mp later with eq|later
  · cases eq; contradiction
  obtain ⟨B,E,rfl⟩ := List.append_of_mem later
  let v : Address := ⟨t,d,p >>> (26-t-d)⟩
  have hj : v.index < 2^d := by
    change p >>> (26-t-d) < _
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
      show d+(26-t-d)=26-t by omega]
    exact hp
  have hpos : 0 < d := by
    by_contra! h
    rw [show d=0 by omega] at low
    exact absurd low (by decide : ¬(256:ℕ) < 224)
  have draw : P.length ∈ draws v (P ++ (g,b)::B) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp),?_⟩
    rw [List.getElem?_append_right (by omega),Nat.sub_self,List.take_left]
    simp only [List.getElem?_cons_zero]
    refine ⟨⟨r,hrange,?_⟩,pass⟩
    have h : Bip.mchgTreeHt t = 26-t := by interval_cases t <;> decide
    change Bip.drawPosAt t r b / 2^(Bip.mchgTreeHt t - d) = p >>> (26-t-d)
    rw [pos,h,Nat.shiftRight_eq_div_pow]
  have eq : P ++ (g,b)::(B ++ (q,a)::E) = (P ++ (g,b)::B) ++ (q,a)::E := by simp
  rw [eq] at hl safe
  have no := no_later hl safe hr addr ht hpos hd hj low draw
  have cutoff : (P ++ (g,b)::B).take (P.length+1) = P ++ [(g,b)] := by
    rw [List.take_append]; simp
  rw [cutoff] at no
  exact False.elim (no (label_eq (P:=P) (e:=(g,b)) hd key).symm)

lemma sampled_entry {P D : Log} {t p : ℕ} (ht : t < 3) (s : Sample P D t p)
    {root pin : Pins} (hl : (P ++ D).length ≤ logCap)
    (safe : ¬failed (pathLabel root) pin (P ++ D))
    (ok : strong widths (history (P ++ D)))
    {d k : ℕ} (len : d+k=26-t) (hp : p < 2^(26-t))
    {q : ByteArray} {a : Digest} (mem : (q,a) ∈ P ++ D) (hr : relevant q)
    (addr : (project (q,a)).address = ⟨t,d,p >>> k⟩)
    (key : keyAt P t p (root (P ++ D.take 1) t) d = some (asWord (masked (bits t d) a)))
    (vis : visible P t d k p a) : project (q,a) ∈ history P := by
  by_cases low : bits t d < 224
  · exact in_history (sample_mem ht s hl safe (by omega : d ≤ 26-t) hp mem hr
      (by rwa [show 26-t-d=k by omega]) low key) hr
  · exact visible_high ht hp ok (by omega : 224 ≤ bits t d) len vis (in_history mem hr) addr rfl
#print axioms sampled_entry
end Lvm6.FocusWire.Frozen
