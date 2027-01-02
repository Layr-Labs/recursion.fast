import PublicFinish76
import PublicFolds76
namespace Trial.Entry.Public.Record76
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot
open Packed674 Packed674.Wire Columns14 Columns14.Input BEEP Machine
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
variable {L : Log} {d : Record76 L} {t : Checked} {vk c : Digest} {pi : Proof}
    {X : Coordinates}
theorem matched (k : Fin 3) {pre : Log} {root : Digest} {cs : Pairs} {P : E2[X]}
    {T : Tup E2 4} {x : Fin (Opening.sites (tree k)) → Word}
    (h : Sites (tree k) L pre root cs P T x) :
    ∃ y, PublicMatches k L pre root cs P T y := by
  obtain ⟨deg,points,dist,enough,hidden,errors⟩ := h
  fin_cases k <;> (
    refine ⟨x,deg,points,dist,?_,?_,?_⟩
    · simp only [public_sites,Layer.public_prefix_eq]; exact enough
    · simp only [public_sites,Layer.public_prefix_eq]; exact hidden
    · simp only [public_sites,Layer.public_prefix_eq]
      exact fun pos dom good same => errors pos dom good same)
def data (d : Record76 L) : PublicData where
  cs := ![d.a,d.b,d.v.cs]
  high := ![highFour d.u.d.high,highFour d.u.e.high,Array.ofFn fun i : Fin 101 => readE d.v.high (16*i.val)]
theorem Valid.public_facts (ok : d.Valid t vk c pi)
    (pre : PublicChain.Prefix) (g : d.Guarded)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) (seen : d.Seen X)
    (tv : PublicChain.Tape c pi d.p (pre.replayPrefix c pi L)) :
    ∃ e T₁ T₂, PublicFacts pre c pi L e (d.message X) T₁ T₂ := by
  obtain ⟨r₀,r₁,r₂,h₀,h₁,h₂⟩ := ok.public_inputs layout clean g
  obtain ⟨c₀,c₁,c₂⟩ := ok.public_captured pre layout clean tv
  obtain ⟨x₀,m₀⟩ := matched 0 seen.first
  obtain ⟨x₁,m₁⟩ := matched 1 seen.middle
  obtain ⟨x₂,m₂⟩ := matched 2 seen.last
  refine ⟨d.data,d.middleMessage X,d.lastMessage X,⟨d.p,(PublicChain.recovered ok.prefixOk).1⟩,
    ?_,⟨d.k,_,x₂,r₂,h₂,⟨ok.root₂.query,ok.root₂.successor,ok.root₂.unique⟩,m₂⟩,
    ⟨d.j,_,x₁,r₁,h₁,⟨ok.root₁.query,ok.root₁.successor,ok.root₁.unique⟩,m₁⟩,
    ⟨d.i,_,x₀,r₀,h₀,⟨ok.root₀.query,ok.root₀.successor,ok.root₀.unique⟩,m₀⟩⟩
  intro k
  fin_cases k
  · exact c₀
  · exact c₁
  · exact c₂
private theorem after_root {k : Fin 3} {r a : Digest} {j : Fin L.length} {q : ByteArray}
    (clean : ¬FullBad L) (bytes : PublicInput.RootBytes k pi r)
    (entry : Layer.PublicRoot (tree k) L r j)
    (actual : PublicInput.RootBytes k pi a)
    (place : Opening76Domain.SeedPlace L (tree k) a q)
    {n : Nat} {s : Future.Draw (n+1)} (seed : Future.Recorded L q s) :
    ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20 := by
  have same := (PublicOutside.root_eq bytes).symm.trans (PublicOutside.root_eq actual)
  subst a
  obtain ⟨_,_,root⟩ := entry.query
  rw [Future.Recorded] at seed
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp seed.1
  refine ⟨⟨i,hi⟩,?_,by change L[i].1.size ≤ _; rw [eq]; exact place.bound.1⟩
  by_contra! h
  apply clean
  right; right
  refine ⟨i,j.val,h,j.isLt,?_⟩
  rw [eq,root]
  exact place.bound
theorem Valid.public_later (ok : d.Valid t vk c pi) (g : d.Guarded)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) : PublicOutside.Later pi L := by
  obtain ⟨r₀,r₁,r₂,_⟩ := ok.public_inputs layout clean g
  have seed : Opening76Domain.SeedPlace L .first d.s.cap d.u.first.seed.query := by
    rw [ok.seed]
    exact first_place ok.prefixOk
  intro k r j bytes entry
  fin_cases k
  · exact after_root clean bytes entry r₀ seed ok.blocks.first.1.1
  · exact after_root clean bytes entry r₁ ok.blocks.seed₁ ok.blocks.mid.1.1
  · exact after_root clean bytes entry r₂ ok.blocks.seed₂ ok.blocks.last.1.1
end
end Trial.Entry.Public.Record76
