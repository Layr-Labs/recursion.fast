import PublicRound76
import PublicView76
import PublicBridge76
import PublicLoad76
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Packed674.Wire
open Machine.Chain (draws four)
open _root_.Trial.Entry.Opening.Trace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
variable {L : Log} {c t : Cursor} {π front v : Proof}
    {cs : Pairs} {ss samples : Array Sample} {y goal : FE2}
theorem folds_first
    (h : View π front v) (run : Four L .first c t samples goal cs ss y)
    (fit : Fits 158 (firstBlock 4744)) (a : CursorAt L v π 158 4072 0 c) :
    Captured L v 0 cs ∧ CursorAt L v π 173 4920 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold firstBlock at fit
  have f₀ : Fits 158 (draws 4744 184 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 158) (o := 4072) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 164 4256 16 u at a₁
  have f₁ : Fits 164 (draws 4928 216 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 164) (o := 4256) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 169 4472 16 w at a₂
  have f₂ : Fits 169 (draws 5144 232 1) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 169) (o := 4472) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 171 4704 0 r at a₃
  have f₃ : Fits 171 (draws 5376 216 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 171) (o := 4704) (b := 0)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 173 4920 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃
theorem folds_middle
    (h : View π front v) (run : Four L .middle c t samples goal cs ss y)
    (fit : Fits 208 (four 9392)) (a : CursorAt L v π 208 8720 0 c) :
    Captured L v 1 cs ∧ CursorAt L v π 225 9536 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold Machine.Chain.four at fit
  have f₀ : Fits 208 (draws 9392 168 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 208) (o := 8720) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 214 8888 16 u at a₁
  have f₁ : Fits 214 (draws 9560 200 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 214) (o := 8888) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 219 9088 16 w at a₂
  have f₂ : Fits 219 (draws 9760 216 3) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 219) (o := 9088) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 223 9304 16 r at a₃
  have f₃ : Fits 223 (draws 9976 232 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 223) (o := 9304) (b := 16)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 225 9536 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃
theorem folds_last
    (h : View π front v) (run : Four L .last c t samples goal cs ss y)
    (fit : Fits 260 (four 13240)) (a : CursorAt L v π 260 12568 0 c) :
    Captured L v 2 cs ∧ CursorAt L v π 277 13384 0 t := by
  obtain ⟨x₁,x₂,x₃,x₄,u,w,r,h₀,h₁,h₂,h₃,out,_⟩ := run
  unfold Machine.Chain.four at fit
  have f₀ : Fits 260 (draws 13240 168 5) := fit.left.left.left
  obtain ⟨_,p₀,eq₀,r₁,e₀,q₀,a₁⟩ := round_trace (j := 0) (p := 260) (o := 12568) (b := 0)
    h h₀ rfl (by decide) (by decide) (by decide) f₀ a
  cases eq₀
  change CursorAt L v π 266 12736 16 u at a₁
  have f₁ : Fits 266 (draws 13408 200 4) := fit.left.left.right
  obtain ⟨_,p₁,eq₁,r₂,e₁,q₁,a₂⟩ := round_trace (j := 1) (p := 266) (o := 12736) (b := 16)
    h h₁ r₁ (by decide) (by decide) (by decide) f₁ a₁
  cases eq₁
  change CursorAt L v π 271 12936 16 w at a₂
  have f₂ : Fits 271 (draws 13608 216 3) := fit.left.right
  obtain ⟨_,p₂,eq₂,r₃,e₂,q₂,a₃⟩ := round_trace (j := 2) (p := 271) (o := 12936) (b := 16)
    h h₂ r₂ (by decide) (by decide) (by decide) f₂ a₂
  cases eq₂
  change CursorAt L v π 275 13152 16 r at a₃
  have f₃ : Fits 275 (draws 13824 232 1) := fit.right
  obtain ⟨_,p₃,eq₃,r₄,e₃,q₃,a₄⟩ := round_trace (j := 3) (p := 275) (o := 13152) (b := 16)
    h h₃ r₃ (by decide) (by decide) (by decide) f₃ a₃
  cases eq₃
  change CursorAt L v π 277 13384 0 t at a₄
  have eq : cs = x₄.1 := congrArg Prod.fst out
  rw [eq,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₄⟩
  intro j
  fin_cases j
  · exact q₀
  · exact q₁
  · exact q₂
  · exact q₃
end Packed674.Columns14.PublicChain
end
section
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine.Chain (Span piece draws)
open _root_.Trial.Entry _root_.Trial.Entry.Public
open BEEP.Grid (atoms pushRead pushDraw)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000
def spans : List Nat → Nat → Nat → List Span
  | [],_,_ => []
  | w::ws,o,b => if w = 0 then (o-b,b) :: spans ws o 0 else spans ws (o+w) (b+w)
def grid := msgsAux [] Internal.schedule 256 112
theorem grid_spans : spans (Internal.schedule.flatMap atoms) 256 112 = grid ∧
    grid.length = 120 := by decide +kernel
variable {L : Log} {π front v : Proof} {s z : NS} {o b : Nat}
theorem route_grid (h : View π front v) {ws : List Nat} (tr : BEEP.Grid.Trace L front s z ws)
    (hs : SharedChain.Buffered v s o b) : Route L v (spans ws o b) s.st z.st := by
  induction tr generalizing o b with
  | nil => exact Route.empty
  | @rd s z w ws nz bound _ ih =>
    rw [spans,ite_eq_right nz]
    apply ih
    obtain ⟨eq,start,_,len,buf⟩ := hs
    have fit : s.off+w ≤ 4552 := by have := h.hf; omega
    refine ⟨by dsimp [pushRead]; omega,by dsimp [pushRead]; omega,fit,by omega,?_⟩
    dsimp only [pushRead]
    rw [buf,← h.body s.off (s.off+w) start (by omega) fit,← eq,
      show s.off+w+136 = o+w by omega,Nat.add_sub_add_right,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  | @draw s z d ws cap mem _ ih =>
    rw [spans,ite_eq_left rfl]
    obtain ⟨eq,start,bound,len,buf⟩ := hs
    have e : BEEP.Grid.query s = digestBytes s.st ++ piece v (o-b,b) := by
      simp only [BEEP.Grid.query,piece,Nat.sub_add_cancel len,buf]
    rw [e] at mem
    exact Route.cons mem (ih ⟨eq,start,bound,by omega,by simp [pushDraw]⟩)
theorem at_two {c : Digest} {pi : Proof} {p : PrefixData}
    (hp : recoverPrefix true c pi L = some p)
    (un : (L.map Prod.fst).Nodup) (he : piece v (16192,192) = header c pi p) :
    At L v 2 p.state := by
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,_,x,_,y,_,d,hd,s,hs,eq⟩ := hp
  cases eq
  apply at_header un (Opening.Trace.Route.first_mem hd) _ (by decide +kernel)
  rw [he]
  exact Opening.Trace.Route.first_mem hs
theorem draw_route {w : Proof} {s : Initial.Data} {a : Digest} {acc : Array Digest} {n : Nat}
    (run : (Initial.draws w n acc a).runLog L = some s) :
    Route L v (List.replicate n (144,0)) a s.state ∧ s.pending = Initial.targets w := by
  induction n generalizing a acc with
  | zero =>
    rw [Initial.draws,OProg.runLog] at run
    rw [← Option.some.inj run]
    exact ⟨Route.empty,rfl⟩
  | succ n ih =>
    rw [Initial.draws] at run
    obtain ⟨b,mem,h⟩ := Layer.query_inv run
    obtain ⟨r,p⟩ := ih h
    rw [List.replicate_succ]
    exact ⟨(Route.blank 144 mem).append r,p⟩
theorem seed_grid {w : Proof} {s : Initial.Data} {p : Digest}
    (run : (Initial.block w p).runLog L = some (some s))
    (q : piece v (104,40) = Initial.root w ++ _root_.Trial.bytes 8 (Initial.nonce w)) :
    Route L v (draws 104 40 34) p s.state ∧ s.pending = Initial.targets w := by
  unfold Initial.block at run
  split at run
  · cases run
  obtain ⟨d,mem,h⟩ := Layer.query_inv run
  split at h
  · rw [Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,raw,same⟩ := h
    change some (some r) = some (some s) at same
    cases same
    obtain ⟨route,pend⟩ := draw_route (v := v) raw
    exact ⟨Route.cons (by rw [q,← ByteArray.append_assoc]; exact mem) route,pend⟩
  · cases h
end Packed674.Columns14.PublicChain
end
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine.Chain (Span piece draws four bridge)
open _root_.Trial.Entry _root_.Trial.Entry.Public Packed674.Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
structure ScheduleFit : Prop where
  seed : Fits 2 (draws 104 40 34)
  front : Fits 37 grid
  mix : span 157 = (4688,56)
  first : Fits 158 (firstBlock 4744)
  left : Fits 173 (bridge 5592 2 3584)
  middle : Fits 208 (four 9392)
  right : Fits 225 (bridge 10208 2 2816)
  last : Fits 260 (four 13240)
theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have body : Fits 37 grid := f.left.left.left.left.left.left.right
  have a := f.left.left.left.left.left.right
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  have x : (msgsAux [] Internal.schedule 256 112).length = 120 := grid_spans.2
  simp only [List.length_append,x,Nat.zero_add] at a b d e g k
  exact ⟨f.left.left.left.left.left.left.left.right,body,a.head,b,d,e,g,k⟩
variable {L : Log} {vk c : Digest} {pi v : Proof} {d : Record76 L} {t : Checked}
theorem recovered {p : PrefixData} {s : Initial.Data}
    (h : Initial.recover c pi L = some (p,s)) : recoverPrefix true c pi L = some p ∧
    (Initial.block (pi.extract 0 (pi.size-59)) p.state).runLog L = some (some s) := by
  unfold Initial.recover at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨p',hp,s',hs,rest⟩ := h
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    exact ⟨hp,hs⟩
theorem starting (valid : d.Valid t vk c pi)
    (lay : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (tv : Tape c pi d.p v) (uniq : (L.map Prod.fst).Nodup) {g w : Cursor}
    (read : Success L (takeBytes 48) (Opening.initialCursor d.o d.z.st) d.u.answers g)
    (run : Success L (group 4) g d.v.eq.lambda w) :
    View d.o.data d.f v ∧ CursorAt L v d.o.data 158 4072 0 w := by
  obtain ⟨hv,he,q,targets⟩ := view valid lay tv
  obtain ⟨recov,block⟩ := recovered valid.prefixOk
  have beginAt := at_two recov uniq he
  obtain ⟨route,pend⟩ := seed_grid block q
  have buf : SharedChain.Buffered v (Transcript.start d.s) 256 112 :=
    ⟨rfl,le_refl _,by change 120 ≤ 4552; decide,by decide,pend.trans targets.symm⟩
  have gridRoute := route_grid hv valid.grid buf
  rw [grid_spans.1] at gridRoute
  have entered := gridRoute _ schedule_fit.front (route _ schedule_fit.seed beginAt)
  rw [grid_spans.2] at entered
  change At L v 157 d.z.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok read
  obtain ⟨_,mem,_,_,file,pos,empty⟩ := group_ok run
  have query : (digestBytes d.z.st ++ piece v (4688,56),w.st) ∈ L := by
    rw [hu,content] at mem
    simp only [Opening.initialCursor,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 4016 ≤ 4016+48),
      Nat.max_eq_right (by decide : 4016+48 ≤ 4016+48+8)] at mem
    rw [show piece v (4688,56) = d.o.data.extract 4016 4072 from
      on_disk hv 4016 56 (by decide) (by decide)]
    exact mem
  refine ⟨hv,entered.step schedule_fit.mix query,?_,?_,by simp [empty]⟩
  · rw [file,hu]; rfl
  · rw [pos,hu]; rfl
end Packed674.Columns14.PublicChain
end
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Packed674.Wire Columns14.Reader
open Machine.Chain (bridge)
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
theorem handoff {L : Log} {c t u w e r : Cursor} {π front v : Proof}
    {l l' : Layer} {cs : Pairs} {p o n price : Nat} {initial : Digest × Array Sample}
    {d root : Digest} {out : Array Sample} {mix : FE2} {high : ByteArray}
    (h : View π front v) (lo : 4016 ≤ o) (hi : o+208+queries l*rowBytes l+8 ≤ 13384)
    (early : (l == .last) = false) (a : CursorAt L v π p o 0 c)
    (fit : Fits p (bridge (o+672) 2 (queries l*rowBytes l)))
    (read : Success L (takeBytes 64) c high u) (seeded : Success L (trialSeed l') u initial w)
    (adv : Success L advance w d e) (rows : Success L (trialRows l root cs #[]) e (n,out) r)
    (grouped : Success L (Wire.group price) r mix t) :
    CursorAt L v π (p+35) (o+208+queries l*rowBytes l+8) 0 t := by
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h lo (by omega) a read seeded
  obtain ⟨mem,rfl⟩ := advance_ok adv
  obtain ⟨rest,_,file,pos,empty⟩ := auth_route h lo hi early fp kp bp
    (root := root) (cs := cs) (poly := #[]) ⟨d,mem,rows⟩ grouped
  have two : extra l = 2 := by simp [extra,early]
  rw [two] at rest
  unfold bridge at fit
  rw [List.append_assoc,List.append_assoc] at fit
  rw [List.append_assoc] at rest
  exact ⟨(seed.append rest) p fit a.state,file,pos,by simp [empty]⟩
end Packed674.Columns14.PublicChain
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot
open Packed674 Packed674.Wire Columns14 Columns14.PublicChain
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 15000
variable {L : Log} {d : Record76 L} {t : Checked} {vk c : Digest} {pi : Proof}
theorem Record76.Valid.public_captured (ok : d.Valid t vk c pi)
    (pre : Prefix) (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) (tv : Tape c pi d.p (pre.replayPrefix c pi L)) :
    Captured L (pre.replayPrefix c pi L) 0 d.a ∧
    Captured L (pre.replayPrefix c pi L) 1 d.b ∧
    Captured L (pre.replayPrefix c pi L) 2 d.v.cs := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,_,_,_,last,claim,p₂⟩ := ok.chain
  have uniq : (L.map Prod.fst).Nodup := by
    by_contra bad
    exact clean (Or.inl bad)
  obtain ⟨h,a⟩ := starting ok layout tv uniq read run
  obtain ⟨_,_,_,_,_,_,_,first,r,s,u,rows,g⟩ := p₀
  obtain ⟨f,b⟩ := folds_first h first schedule_fit.first a
  have i := handoff (l := .first) h (by decide) (by decide) (by decide) b schedule_fit.left r s u rows g
  obtain ⟨_,_,_,_,_,_,_,middle,r,s,u,rows,g⟩ := p₁
  obtain ⟨m,b⟩ := folds_middle h middle schedule_fit.middle i
  have j := handoff (l := .middle) h (by decide) (by decide) (by decide) b schedule_fit.right r s u rows g
  exact ⟨f,m,(folds_last h p₂ schedule_fit.last j).1⟩
end Trial.Entry.Public
end
end
