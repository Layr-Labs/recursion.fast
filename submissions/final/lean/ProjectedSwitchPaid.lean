import ProjectedSwitchClaim

-- ProjectedSwitchThrough.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
namespace Restricted
open Lvm (FE2)
open ProjectedCoins (scalarValue)
open ProjectedRun (firstRead lastRead)
variable {L:Log} {o:Opened} {ω:ProjectedSetup.Both} {pub:Public}
  {prev:Digest} {rd:CompactB.Reader} {R:Outer} {r:Middle} {D:Decoder}
theorem early_step {z:First} {v:Tape} {D₀:ProjectedPack.decoder}
    {fold:Rows16→Rows2} {W:Word}
    (hd:Function.LeftInverse D (linear r))
    (hc : ¬Bad L) (hw : ¬Wide L) (hω:ProjectedSetup.Ready ω L)
    (hy:z.Y=wires L z.root)
    (ho:OpenLog L pub .outer z.root prev rd o)
    (hm:Authenticated L .outer z.root (List.ofFn v) o.rows)
    (hf:z.exit R D₀ fold)
    (hb:z.points∉collide (candidates r z.V))
    (hn:funded L (outer z R r) o.challenge.draw)
    (hz:scalarValue o.carry.draw∉carryBad r z.V R z.weight z.score
      (uniq v) (firstRead z.terms ∘ openedRows hm) z.points z.ys)
    (hv:valid (code r) (sites z.V) 12905 D
      (carried z.V R z.weight z.score (uniq v) (firstRead z.terms ∘ openedRows hm)
        z.points z.ys (scalarValue o.carry.draw)) W) :
    let m:=flatten D W
    encoded r (reshape m)=W∧m∈pinned (candidates r z.V) z.points z.ys ∧
      ∃ U,z.recovered L R D₀ fold m U:=by
  obtain ⟨P,T,e,hr,hnot⟩:=hn
  subst L
  have hk:=First.canonical_read (z:=z) hc hr hm hy
  obtain ⟨he,hx,hs,U,hrest⟩ :=
    acrossObserved (r:=r) (R:=R) (D₀:=D₀) (Ω:=ProjectedPack.sites z.Y)
      (T:=z.two) (S:=z.init) (fold:=fold) (x:=FE2.toE2 z.terms.x) (β:=FE2.toE2 z.terms.β)
      (p:=z.terms.pointTable) (b:=z.terms.reply) (g:=ProjectedRun.decode z.terms.g₃)
      (u:=z.points) (a:=z.ys) (Y:=z.V) (root:=z.root) (o:=o) (v:=v)
      (W:=W) hd hf hb hnot hc hw hr hω ho hm hk (reads_opened hm (firstRead z.terms)) hz hv
  exact ⟨he,hx,U,hs,hrest⟩
theorem late_step {z:Second} {v:Last.Tape} {fold:Second.Fold}
    {Nl:ℕ} {h:List LeanVM.Protocol.Compile.Ev}
    (hc : ¬Bad L) (hw : ¬Wide L) (hω:ProjectedSetup.Ready ω L)
    (hy:z.V=Last.word L z.root) (he:z.init.Y=received z.V)
    (ho:OpenLog L pub .middle z.root prev rd o)
    (hm:Authenticated L .middle z.root (List.ofFn v) o.rows)
    (hf:z.exit r D fold)
    (hn:funded L (middle z r) o.challenge.draw)
    (hread:Last.result z.s z.header r z.weight z.score (Last.uniq v)
      (Last.answers (lastRead z.terms) hm) Nl h) :
    ∃ U∈Last.readings z.s z.header,Last.machine z.s h Nl U ∧
      ∃ W,z.recovered L r D fold U W:=by
  obtain ⟨P,T,e,hr,hnot⟩:=hn
  subst L
  have hk:=Second.canonical_read (z:=z) hc hr hm hy he
  obtain ⟨U,hu,hU,hs,W,hrest⟩ :=
    Last.acrossObserved (r:=r) (D:=D) (Ω:=sites z.V)
      (Q:=z.two) (S:=z.init) (fold:=fold) (x:=FE2.toE2 z.terms.x) (β:=FE2.toE2 z.terms.β)
      (p:=z.terms.pointTable) (a:=z.terms.reply) (g:=ProjectedRun.decode z.terms.g₃)
      (s:=z.s) (h₀:=z.header) (h:=h) (Nl:=Nl) (root:=z.root) (o:=o) (v:=v)
      hf hnot hc hw hr hω ho hm hk hread
  exact ⟨U,hu,hU,W,hs,hrest⟩
end Restricted
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchPaid.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
namespace Restricted
open Lvm.FS (Scheme)
open Quad.Tasks.Pay
open ProjectedFront (Input Verified)
open ProjectedRun (auth₀ auth₁ firstRead lastRead firstTape lastTape Terms)
variable (S:Scheme) (base:Headers) (R:Outer) {r:Middle} (hr:Valid r)
  (fallback:Decide)
variable {L:Log} {vk c:Digest} {packet:ByteArray} {x:Input}
  {ω:ProjectedSetup.Both} {D:Decoder}
theorem early_logged {D₀:ProjectedPack.decoder} {fold:Rows16→Rows2}
    {W:Word} (hd:Function.LeftInverse D (linear r))
    (hl:live L) (hn:L.length≤logCap) (hω:ProjectedSetup.Ready ω L)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x)
    (hf:(firstLog L packet x).exit R D₀ fold)
    (hW:valid (code r) (sites (firstLog L packet x).V) 12905 D (nextLog R hv) W) :
    let z:=firstLog L packet x
    let m:=flatten D W
    encoded r (reshape m)=W∧m∈pinned (candidates r z.V) z.points z.ys ∧
      ∃ U,z.recovered L R D₀ fold m U:=by
  obtain ⟨hc,hw,_⟩:=hl L ⟨[],List.append_nil _⟩
  obtain ⟨_,ho⟩:=hv.opening.core.first
  have hq:=paid_outer_query S base R hr fallback hl hn hb hv
  have hu:=paid_binding S base R hr fallback hc hb hv
  have hz:=paid_outer_carry S base R hr fallback hc hb hv
  rw [← next_log R hv,First.next,first_values hv] at hW
  exact early_step (z:=firstLog L packet x) (v:=firstTape x.opening.core)
    (o:=x.opening.core.first) (R:=R) (W:=W) (D₀:=D₀) (fold:=fold)
    hd hc hw hω rfl ho (auth₀ hv.opening) hf hu hq hz hW
theorem late_logged {fold:Second.Fold} {j Nl:ℕ} {h:List LeanVM.Protocol.Compile.Ev}
    (hl:live L) (hn:L.length≤logCap) (hω:ProjectedSetup.Ready ω L)
    (hb:Covered S base R hr fallback L) (hv:Verified L vk c packet x)
    (hj:DateAt L packet x j)
    (hf:(secondLog R hv (fullHeader S base L x j)).exit r D fold)
    (hread : let z := secondLog R hv (fullHeader S base L x j)
             Last.result z.s z.header r z.weight z.score (Last.uniq (lastTape x.opening.core))
               (Last.answers (lastRead (Terms.middle x.opening.core)) (auth₁ hv.opening)) Nl h) :
    let z:=secondLog R hv (fullHeader S base L x j)
    ∃ U∈Last.readings z.s z.header,Last.machine z.s h Nl U ∧
      ∃ W,z.recovered L r D fold U W:=by
  obtain ⟨hc,hw,_⟩:=hl L ⟨[],List.append_nil _⟩
  obtain ⟨_,_,_,_,ho⟩:=hv.opening.core.stage
  have hq:=paid_middle_query S base R hr fallback hl hn hb hv hj
  exact late_step (z:=secondLog R hv (fullHeader S base L x j)) (v:=lastTape x.opening.core)
    (o:=x.opening.core.second) (r:=r) (D:=D) (fold:=fold) (h:=h) (Nl:=Nl)
    hc hw hω rfl rfl ho (auth₁ hv.opening) hf hq hread
end Restricted
end
end Lvm6.ProjectedSwitch
end
