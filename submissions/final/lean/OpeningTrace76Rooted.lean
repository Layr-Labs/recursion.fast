import OpeningTrace76Window
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire Columns14.Reader _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {l : Layer} {L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {c t : Cursor} {out : Nat × Array Packed674.Sample}
theorem Four.empty {samples ss : Array Packed674.Sample} {target y : FE2}
    (h : Four L l c t samples target cs ss y) : t.pending = .empty := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,_⟩ := h
  obtain ⟨s₀,_,eq₀,r₀,_⟩ := one h₀ (j:=0) rfl (by decide)
  cases eq₀
  obtain ⟨s₁,_,eq₁,r₁,_⟩ := one h₁ (j:=1) r₀ (by decide)
  cases eq₁
  obtain ⟨s₂,_,eq₂,r₂,_⟩ := one h₂ (j:=2) r₁ (by decide)
  cases eq₂
  obtain ⟨_,_,_,_,_,empty⟩ := fixed h₃ (j:=3) r₂ (by decide) (by cases l <;> decide)
  exact empty
def SeedAt (l : Layer) (L : Log) (root : Digest) (i : Fin L.length) :=
  Wire.ticket L[i.val].2 < fee (Opening.seedPrice l) ∧ InWins root L[i.val].1
def Rooted (l : Layer) (L : Log) (root : Digest) :=
  ∃ i j : Fin L.length, SeedAt l L root i ∧ RootEntry l L root j ∧ j.val < i.val
theorem Auth.Openings.rooted (h : Openings L l root cs poly c out t)
    (clean : ¬FullBad L) (seed : ∃ i, SeedAt l L root i) : Rooted l L root := by
  obtain ⟨i,hi⟩ := seed
  obtain ⟨j,hj,before⟩ := h.root_entry hi.2 clean
  exact ⟨i,j,hi,hj,before⟩
theorem Early.next_seed {s z : PartialOpening} (h : Early L l s c z t cs) :
    ∃ i, SeedAt (if l == .first then .middle else .last) L z.next.1 i := by
  obtain ⟨_,_,u,_,v,_,_,_,_,_,_,_,_,four,read,_,seed,_,_,_,eq⟩ := h
  have size : (seedQuery v).size ≤ queryCap := by
    obtain ⟨_,_,sz,rfl⟩ := take_ok read
    simp only [seedQuery,ByteArray.size_append,ByteArray.size_extract,four.empty,
      ByteArray.empty_append,sz,show (digestBytes u.st).size = 32 from u.st.size_toArray]
    unfold queryCap
    omega
  obtain ⟨i,_,paid,window⟩ := later_entry seed size
  rw [eq]
  exact ⟨i,paid,window⟩
theorem Run.rooted {target : FE2} {v : Pending} {a b : Pairs}
    {tag : Digest} {check : Equation → Bool} {p : PrefixData} {s : Initial.Data}
    {stmt : Digest} {pi : Proof}
    (run : Run L target (s.cap,s.samples) c v t a b)
    (hp : Initial.recover stmt pi L = some (p,s))
    (last : (Opening.rows v t tag check).runLog L = some true) (clean : ¬FullBad L) :
    ∃ answers u w j x k y,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v t ∧
      Rooted .first L s.cap ∧ Rooted .middle L j.next.1 ∧ Rooted .last L k.next.1 := by
  obtain ⟨answers,u,w,j,x,k,y,_,_,ha,hg,hf,hm,hr,af,am,ar,_⟩ := run.authenticated last
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := af
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,middle,_⟩ := am
  obtain ⟨i,_,paid,window⟩ := initial_entry hp
  exact ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr,first.rooted clean ⟨i,paid,window⟩,
    middle.rooted clean hf.next_seed,ar.rooted clean hm.next_seed⟩
end Trial.Entry.Opening.Trace
