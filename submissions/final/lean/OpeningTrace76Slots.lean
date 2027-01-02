import OpeningTrace76Past
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (queryAt queryAt_mem)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def gridSpan := (Columns14.Internal.schedule.flatMap Grid.atoms).count 0
def seedIndex : Layer → Nat
  | .first => 2
  | .middle => 2+35+gridSpan+1+15
  | .last => 2+35+gridSpan+1+15+30+1+3+1+17
def blockIndex : Layer → Nat
  | .first => 2+35+gridSpan+1
  | .middle => seedIndex .middle + 30+1+3+1
  | .last => seedIndex .last + 30+1+3+1
def drawIndex : Layer → Nat
  | .first => seedIndex .middle+30+1
  | .middle => seedIndex .last+30+1
  | .last => blockIndex .last+17+1
def rootAt (l : Layer) (t : Log) : Digest :=
  let q := queryAt t (seedIndex l)
  win q (q.size-40)
def roots : Opening76Bank.Roots := fun l pre q => rootAt l (history pre q)
structure SeedSlot (l : Layer) (t : Log) (root : Digest) : Prop where
  placed : ∃ q d, Slot t (seedIndex l) q d ∧ win q (q.size-40) = root ∧ InWins root q
variable {l : Layer} {L t u pre tail : Log} {n i : Nat} {q : ByteArray} {d root : Digest}
theorem SeedSlot.next (h : SeedSlot l t root) (g : Adds t u n) : SeedSlot l u root := by
  obtain ⟨r,a,slot,read,win⟩ := h.placed
  exact ⟨r,a,slot.next g,read,win⟩
theorem SeedSlot.rootAt_eq (h : SeedSlot l t root) : rootAt l t = root := by
  obtain ⟨r,a,slot,read,_⟩ := h.placed
  simpa only [rootAt,queryAt,Slot,show t.reverse[seedIndex l]? = some (r,a) from slot,
    Option.getD_some] using read
theorem SeedSlot.prefix (h : SeedSlot l t root) (hist : History L q t)
    (clean : ¬FullBad L) (log : L = (pre ++ [(q,d)]) ++ tail) :
    roots l pre q = root ∧ ∃ r, InWins root r ∧ ∃ a, (r,a) ∈ pre := by
  have past := hist.prefix clean log
  have ok : ¬FullBad pre := by
    subst L
    exact not_fullBad_of_append (not_fullBad_of_append clean)
  refine ⟨?_,?_⟩
  · rw [roots,past.canonical ok,h.rootAt_eq]
  · obtain ⟨r,a,slot,_,win⟩ := h.placed
    exact ⟨r,win,a,past.sub _ slot.mem⟩
theorem SeedSlot.before (h : SeedSlot l t root) (hist : History L q t)
    (clean : ¬FullBad L) (log : L = (pre ++ [(q,d)]) ++ tail)
    {j : Fin L.length} (atRoot : L[j.val].2 = root) :
    j.val < pre.length ∧ roots l pre q = root := by
  obtain ⟨eq,r,win,a,mem⟩ := h.prefix hist clean log
  refine ⟨?_,eq⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp mem
  have ki : k < L.length := by rw [log]; simp; omega
  have kr : L[k] = (r,a) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ki,log,List.append_assoc,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,he]
  by_contra! late
  apply clean
  right; right
  refine ⟨k,j.val,by omega,j.isLt,?_⟩
  rwa [atRoot,kr]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {c w : Cursor} {p : PrefixData} {stmt : Digest} {pi : Proof}
    {s : Initial.Data}
theorem first_suffix {v : Proof} (st : Digest) (ds : Array Digest) (last : Digest)
    (size : ¬v.size < Initial.table+3) :
    let q := Initial.question v st
    win q (q.size-40) = (Initial.build v ds last).cap := by
  let cap := Initial.root v
  let n := Trial.bytes 8 (Initial.nonce v)
  have hc : cap.size = 32 := by
    unfold cap Initial.root
    unfold Initial.table Initial.frontEnd at size
    rw [ByteArray.size_extract]
    unfold Initial.frontEnd
    omega
  have hn : n.size = 8 := by simp [n,Trial.bytes,ByteArray.size]
  have root : (Initial.build v ds last).cap.toList = cap.data.toList := by
    simp only [Initial.build]
    unfold cap at *
    generalize Initial.root v = x at hc ⊢
    apply List.ext_getElem
    · simp [show x.data.size = 32 from hc]
    intro i hi hj
    have hl : i < x.size := by simpa using hj
    simp only [Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos x i hl
  change win (digestBytes st ++ cap ++ n) ((digestBytes st ++ cap ++ n).size-40) = _
  rw [ByteArray.append_assoc,ByteArray.size_append,ByteArray.size_append,hc,hn,
    show (digestBytes st).size + (32+8) - 40 = (digestBytes st).data.toList.length by simp]
  unfold win FS.qb
  rw [ByteArray.data_append,Array.toList_append,List.drop_left,ByteArray.data_append,
    Array.toList_append,← root,Scheme.dg_toList_append]
theorem first_track (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ t, t.length = 37 ∧ Track L t s.state ∧ SeedSlot .first t s.cap := by
  obtain ⟨u,len,start,size⟩ := recovered_anchor hp
  obtain ⟨seg,eq,_,fin,out,_⟩ := recovered_seed hp
  obtain ⟨i,key,_,window⟩ := Auth.initial_entry hp
  rw [key,← eq] at window
  have hist : History L seg.query u := by
    have cap := window.1
    rw [eq,Initial.question,ByteArray.append_assoc] at cap ⊢
    exact start.atQuery cap
  have read : win seg.query (seg.query.size-40) = s.cap := by
    rw [eq,congrArg Initial.Data.cap out]
    exact first_suffix _ _ _ size
  refine ⟨_,?_,hist.finish fin,⟨seg.query,seg.draw 0,?_,read,window⟩⟩
  · rw [trail_length,len]
  · rw [show seedIndex .first = u.length from len.symm]
    exact trail_slot
theorem grid_track {f : ByteArray} {a z : NS} {ws : List Nat}
    (tr : Grid.Trace L f a z ws) (start : Track L t a.st) :
    ∃ u, Adds t u (ws.count 0) ∧ Track L u z.st := by
  induction tr generalizing t with
  | nil => exact ⟨t,Adds.refl _,start⟩
  | rd nz _ _ ih => simpa [nz] using ih start
  | draw cap mem _ ih =>
    obtain ⟨u,g,h⟩ := ih (start.step cap mem)
    refine ⟨u,?_,h⟩
    simpa [Nat.add_comm] using (Adds.step _ _).trans g
theorem group_track {price : Nat} {x : FE2} (run : Success L (group price) c x w)
    (start : Track L t c.st) (small : c.pending.size ≤ 8192) :
    ∃ u, Adds t u 1 ∧ Track L u w.st ∧ w.pending = .empty := by
  obtain ⟨_,mem,_,_,_,_,empty⟩ := group_ok run
  have cap : (digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8))).size ≤ queryCap := by
    rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    unfold queryCap
    omega
  exact ⟨_,Adds.step _ _,start.step cap mem,empty⟩
theorem lambda_track {o : Transport.Opening} {f ans : ByteArray} {z : NS} {x : FE2}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (read : Success L (takeBytes 48) (initialCursor o z.st) ans c)
    (run : Success L (group 4) c x w) :
    ∃ t, t.length = blockIndex .first ∧ Track L t w.st ∧ w.pending = .empty ∧ SeedSlot .first t s.cap := by
  obtain ⟨u,len,start,slot⟩ := first_track hp
  obtain ⟨v,g,grid⟩ := grid_track tr start
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨t,h,endTrack,empty⟩ := group_track run grid (by
    simp only [initialCursor,ByteArray.empty_append,sz]; decide)
  refine ⟨t,?_,endTrack,empty,slot.next (g.trans h)⟩
  rw [h.len,g.len,len]
  rfl
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (digestAt pairAt)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t u : Log} {n i price j : Nat} {s z : RState} {c w : Cursor} {l : Layer}
    {e : Round n} {q : ByteArray} {d : Digest} {cs : Pairs}
theorem Slot.digest (h : Slot t i q d) : digestAt t i = d := by
  rw [Machine.Chain.digestAt,h,Option.getD_some]
def PairSlot (t : Log) (i : Nat) (ab : FE2 × FE2) :=
  ∀ {u n}, Adds t u n → pairAt u i = ab
theorem pair_slot (e : Round n) :
    PairSlot (trail e.segment.query t e.segment.draw) t.length e.pairFE := by
  intro u m h
  have a : Slot u t.length e.segment.query (e.segment.draw 0) := (trail_slot).next h
  rw [trail] at h
  have b := trail_slot.next h
  rw [pairAt,a.digest,show t.length+1 = ((e.segment.query,e.segment.draw 0)::t).length from rfl,b.digest]
  exact Prod.ext (FE2.toE2_injective (congrArg Prod.fst e.pair).symm)
    (FE2.toE2_injective (congrArg Prod.snd e.pair).symm)
theorem round_track (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (small : c.pending.size ≤ 16) :
    History L e.segment.query t ∧
    ∃ u, Adds t u (n+2) ∧ Track L u w.st ∧ PairSlot u t.length e.pairFE := by
  obtain ⟨len,fin,v,nonce,hv,hn,eq,_⟩ := h.layout
  have hist : History L e.segment.query t := by
    rw [eq]
    apply start.atQuery
    have le : count l j ≤ 9 := by
      unfold count
      split <;> omega
    rw [ByteArray.size_append,ByteArray.size_append,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,hv,hn,len]
    unfold queryCap
    omega
  exact ⟨hist,_,trail_adds,hist.finish fin,pair_slot e⟩
def rounds (l : Layer) := if l == .first then 15 else 17
def challenges (l : Layer) (t : Log) :=
  let i := blockIndex l
  #[pairAt t i,pairAt t (i+6),pairAt t (i+11),pairAt t (i+(if l == .first then 13 else 15))]
def PairsAt (l : Layer) (t : Log) (cs : Pairs) :=
  ∀ {u n}, Adds t u n → challenges l u = cs
theorem PairsAt.next (h : PairsAt l t cs) (g : Adds t u n) : PairsAt l u cs :=
  fun k => h (g.trans k)
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section
def third (l : Layer) := if l == .first then 0 else 2
variable {L t : Log} {c w : Cursor} {l : Layer} {cs : Pairs} {target y : FE2}
    {ss samples : Array Packed674.Sample}
theorem third_step {s z : RState}
    (h : Success L (step l (priceAt l 2) s) c (.yield z) w)
    (range : s.2.2.2 = [2:4]) :
    ∃ e : Round (third l), RoundAt e L l (priceAt l 2) 2 c w s z ∧ w.pending.size ≤ 16 := by
  by_cases ne : l = .first
  · subst l
    obtain ⟨_,e,eq,a,_,empty⟩ := fixed h (j:=2) range (by decide) (by decide)
    cases eq
    exact ⟨e,a,by rw [empty]; decide⟩
  · obtain ⟨_,e,eq,a,_,size,_⟩ :=
      live h (j:=2) (m:=0) range (by decide) rfl (by cases l <;> first | contradiction | decide)
    cases eq
    rw [show third l = 2 by simp [third,ne]]
    exact ⟨e,a,size.le⟩
theorem block_track (h : Four L l c w samples target cs ss y) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ u, Adds t u (rounds l) ∧ Track L u w.st ∧ w.pending = .empty ∧ PairsAt l u cs := by
  obtain ⟨x₁,x₂,x₃,x₄,c₁,c₂,c₃,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨_,e₀,he₀,a₀,_,size₀,_⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  cases he₀
  obtain ⟨_,e₁,he₁,a₁,_,size₁,_⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  cases he₁
  obtain ⟨e₂,a₂,size₂⟩ := third_step h₂ a₁.next
  obtain ⟨_,e₃,he₃,a₃,_,empty₃⟩ := fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  cases he₃
  obtain ⟨_,u₀,g₀,t₀,p₀⟩ := round_track a₀ (by decide) start (by rw [empty]; decide)
  obtain ⟨_,u₁,g₁,t₁,p₁⟩ := round_track a₁ (by decide) t₀ size₀.le
  obtain ⟨_,u₂,g₂,t₂,p₂⟩ := round_track a₂ (by decide) t₁ size₁.le
  obtain ⟨_,u₃,g₃,t₃,p₃⟩ := round_track a₃ (by decide) t₂ size₂
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  refine ⟨u₃,?_,t₃,empty₃,?_⟩
  · rw [show rounds l = 6+5+(third l+2)+2 by cases l <;> decide]
    exact ((g₀.trans g₁).trans g₂).trans g₃
  intro u n g
  have b₀ := p₀ (g₁.trans (g₂.trans (g₃.trans g)))
  have b₁ := p₁ (g₂.trans (g₃.trans g))
  have b₂ := p₂ (g₃.trans g)
  have b₃ := p₃ g
  rw [g₂.len,g₁.len,g₀.len,len] at b₃
  rw [g₁.len,g₀.len,len] at b₂
  rw [g₀.len,len] at b₁
  rw [len] at b₀
  have eq₃ : blockIndex l + 6 + 5 + (third l + 2) =
      blockIndex l + (if l == .first then 13 else 15) := by cases l <;> rfl
  rw [eq₃] at b₃
  rw [challenges,b₀,b₁,b₂,b₃,eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]
  rfl
end
end Trial.Entry.Opening.Trace.Route
end
