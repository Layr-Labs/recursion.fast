import PrivateHistory
import PrivateReplay
import PrivateRun
import PrivateRoot
import PrivateFold
import PrivateOpened
import PrivateKey
section
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
def extra (l : Layer) := if l == .last then 1 else 2
section
variable {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
theorem rows_offsets {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (Trial.trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [Trial.trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
  | cons p ps ih =>
    rw [Trial.trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨hk,sz,pending⟩ := readRow_offsets (Trial.read_trial_row hrow)
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state (Trial.read_trial_row hrow)).2
          have nextBuf : cur.pending = if l == .last then ByteArray.empty else
              cur.pi.extract start cur.k := by
            rw [pending,buf,pi]
            split
            · rfl
            · exact Lvm6.Inner4Ary.Node.extract_append_extract _ le step sz
          obtain ⟨bound,k,b⟩ := ih hs (le.trans step) nextBuf
          rw [pi] at b bound
          refine ⟨fun _ => bound sz,?_,b⟩
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e
end
theorem on_disk (h : View π front v) (a n : Nat) (lo : 4000 ≤ a) (hi : a+n ≤ 14904) :
    piece v (a+688,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+688+n = a+n+688 by omega,h.disk _ _ lo (by omega) hi]
theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 4000 ≤ o) (hi : o+200 ≤ 14904)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (Trial.trialSeed l) u initial t) :
    Route L v (draws (o+688) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Packed674.Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+688,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Packed674.Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩
theorem counters {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {n : Nat} {out : Array Packed674.Sample}
    (early : (l == .last) = false) (_anchor : Anchored L c.st)
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (Trial.trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) t) :
    t.pi = c.pi ∧ t.k = c.k+8+Trial.queries l*rowBytes l ∧
    t.pending = c.pi.extract (c.k+8) t.k ∧
    ∃ d ps, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (Trial.trialDraw l d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) := by
  obtain ⟨d,mem,run⟩ := auth
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := Internal.rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := Trial.take_raw read
  obtain ⟨st,file,_⟩ := Trial.rows_state opened
  obtain ⟨_,pos,pend⟩ := rows_offsets opened (Nat.le_refl _) (by simp [early])
  rw [len] at pos
  simp only [early,Bool.false_eq_true,↓reduceIte] at pend
  exact ⟨file,pos,pend,d,ps,mem,by rw [st]; exact draw⟩
theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 4000 ≤ o) (hi : o+208+Trial.queries l*rowBytes l+8 ≤ 14904)
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : ∃ d, (digestBytes c.st ++ c.pending,d) ∈ L ∧ Success L (Trial.trialRows l root cs poly) {c with st := d,pending := .empty} (n,out) r)
    (grouped : Success L (Packed674.Wire.group price) r mix t) :
    Route L v ([(o+688+104,96)] ++ draws (o+688+200) 8 (extra l) ++
      [(o+688+208,Trial.queries l*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+688+104,96)] ++ draws (o+688+200) 8 (extra l)) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+Trial.queries l*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨pr,kr,br,d,ps,mem,draw⟩ := counters early anchor auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+688+104,96)] c.st d := by
    apply Route.one
    rw [show o+688+104 = o+104+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+688+200) 8 (extra l)) d r.st := by
    apply draw_route (ps := ps)
    rw [show o+688+200 = o+200+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+688+208,Trial.queries l*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+688+208 = o+208+688 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,pr,file,kr,pos] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(Trial.queries l*rowBytes l+8) = o+200+8+Trial.queries l*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩
end Packed674.Columns14.SharedChain
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Packed674.Wire
open Machine.Chain (Span first_match piece piece_empty initialSpans
  draws four bridge delta restCount payload)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open BEEP
variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
def between (k : Fin 3) (o : Nat) :=
  bridge (o+816+688) (extra (tree k)) (Trial.queries (tree k)*rowBytes (tree k))
structure Milestones (L : Log) (v π : Proof) (p o : Nat) (k : Fin 3) (z : Packed674.Wire.State)
    (e : Early) : Prop where
  seed : ∃ w, Success L (Trial.trialSeed (if tree k == .first then .middle else .last)) w z.1 e.request.cursor ∧
    CursorAt L v π (p+17) (o+816) 64 w
  beforeDraw : At L v (p+47) e.request.cursor.st
  draw : At L v (p+48) e.request.state
  group : At L v (p+49+(extra (tree k))) e.groupStart.st
theorem early_trace {k : Fin 3} {s z : Reader.PartialOpening} {i j : Cursor} {next : Fin 3} {e : Early}
    (h : View π front v) (run : Trial.EarlyAt L k next s z i j c t e)
    (step : (if tree k == .first then Layer.middle else .last) = tree next)
    (lo : 4000 ≤ o) (hi : o+816+208+Trial.queries (tree k)*rowBytes (tree k)+8 ≤ 14904)
    (early : (tree k == .last) = false) (anchor : Anchored L c.st)
    (fit : Fits p (four (o+688))) (link : Fits (p+17) (between k o))
    (a : CursorAt L v π p o 0 c) :
    Captured L v p e.block.challenges ∧ Milestones L v π p o k (Reader.state z) e ∧ Anchored L t.st ∧
    CursorAt L v π (p+17+(between k o).length) (o+816+208+Trial.queries (tree k)*rowBytes (tree k)+8) 0 t := by
  obtain ⟨u,w,fold,read,seeded⟩ := run.link
  have seeded := seeded.source.1
  rw [← step] at seeded
  obtain ⟨pairs,au⟩ := folds_trace h fold.run lo (by omega) fit a
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h (by omega) (by omega) au read seeded
  have aw : Anchored L w.st := by rw [(take_ok read).2.2.2]; exact (BEEP.TrialProof.folds_run fold.run anchor).1
  obtain ⟨n,auth⟩ := run.auth.run
  obtain ⟨route,before,ft,kt,bt⟩ := auth_route (o := o+816) h (by omega) hi early (BEEP.TrialProof.seed_run seeded aw).1
    fp kp bp ⟨_,run.auth.mem,auth⟩ run.group
  have both : Route L v (between k o) u.st t.st := by
    unfold between bridge
    rw [List.append_assoc,List.append_assoc]
    rw [List.append_assoc] at route
    exact seed.append route
  refine ⟨pairs,?_,⟨_,run.auth.finish.extend _,(group_ok run.group).2.1⟩,both _ link au.state,ft,kt,by simp [bt]⟩
  unfold between bridge at link
  rw [List.append_assoc,List.append_assoc] at link
  have beforeDraw : At L v (p+47) e.request.cursor.st := seed _ link.left au.state
  refine ⟨⟨w,seeded,?_⟩,beforeDraw,?_,?_⟩
  · have empty : u.pending = .empty := by simp [au.pending]
    rw [(take_ok read).2.2.2]
    exact ⟨au.state,au.file,by dsimp only; rw [au.pos],by
      dsimp only; rw [empty,ByteArray.empty_append,(take_ok read).2.1,au.pos,au.file]⟩
  · refine beforeDraw.step link.right.head ?_
    have mem := run.auth.mem
    rw [bp] at mem
    rw [show o+816+688+104 = o+816+104+688 by omega,on_disk h _ _ (by omega) (by omega)]
    exact mem
  · have rem := link.right
    rw [← List.append_assoc] at rem
    have result := before _ rem.left beforeDraw
    simp only [List.length_append,List.length_cons,List.length_nil,draws,List.length_replicate] at result
    rwa [show p+49+(extra (tree k)) = p+47+(0+1+((extra (tree k))+1)) by omega]
def privateInitial : List Span := [(0,0),(0,56)] ++ draws 120 40 29
structure ScheduleFit : Prop where
  header : span 1 = (0,56)
  seed : Fits 2 (draws 120 40 29)
  front : Fits 32 privateSpans
  mix : span 152 = (4688,56)
  first : Fits 153 (four 4744)
  left : Fits 170 (between 0 4056)
  middle : Fits 205 (four 9616)
  right : Fits 222 (between 1 8928)
  last : Fits 257 (four 13720)
theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have initialFact : Fits 0 privateInitial := f.left.left.left.left.left.left.left
  have body : Fits 32 privateSpans := f.left.left.left.left.left.left.right
  have a : Fits ((privateInitial ++ privateSpans).length+0) [(4688,56)] := by
    simpa only [Nat.zero_add,Nat.add_zero] using! f.left.left.left.left.left.right
  have i : privateInitial.length = 32 := rfl
  have x := privateLength
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  simp only [List.length_append,i,x,Nat.zero_add,Nat.add_zero] at a b d e g k
  exact ⟨initialFact.tail.head,initialFact.tail.tail,body,a.head,b,d,e,g,k⟩
theorem starting {token : ByteArray} {st d : Digest} {u : Cursor} {last : V.NS}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {goal : FE2} {eq : Equation}
    (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ (front.extract 0 120).extract 0 56,st) ∈ L)
    (seeded : Success L (Trial.trialSeed .first) {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} initial u)
    (drive : ∀ k : V.NS → OProg Bool, (k last).runLog L = some true →
      (V.driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true) (anchor : Anchored L last.st)
    (run : Trial.Run token L {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} u {u with st := last.st,pending := last.buf} goal initial eq e) :
    At L v 152 last.st ∧ Anchored L e.v.st ∧ CursorAt L v π 153 4056 0 e.v := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 56,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} =
      digestBytes st ++ piece v (120,40) := by
    simp only [Packed674.Wire.seedQuery,Internal.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 3864 ≤ 3864+32),Nat.max_eq_right (by decide : 3864+32 ≤ 3864+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 3864 3904 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  change u.k = 4000 at kp
  change u.pi = π at fp
  have frontRoute := front_route h bp drive
  have entered := frontRoute _ sf.front (seed _ sf.seed beginAt)
  rw [privateLength] at entered
  change At L v 152 last.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok run.answers
  obtain ⟨_,mem,_,_,file,pos,buf⟩ := group_ok run.mix
  have noBuf : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have query : (digestBytes last.st ++ piece v (4688,56),e.v.st) ∈ L := by
    rw [hu,content] at mem
    simp only [noBuf,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 4000 ≤ 4000+48),
      Nat.max_eq_right (by decide : 4000+48 ≤ 4000+48+8)] at mem
    rw [show piece v (4688,56) = π.extract 4000 4056 from
      on_disk h 4000 56 (by decide) (by decide)]
    exact mem
  refine ⟨entered,⟨_,anchor.extend _,query⟩,entered.step sf.mix query,?_,?_,by simp [buf]⟩
  · rw [file,hu]; exact fp
  · rw [pos,hu]; change u.k+48+8 = _; rw [kp]
structure HistoryAt (L : Log) (v π : Proof) (e : Execution) : Prop where
  first : CursorAt L v π 153 4056 0 e.v
  left : Milestones L v π 153 4056 0 e.a e.first
  middle : CursorAt L v π 205 8928 0 e.i
  right : Milestones L v π 205 8928 1 e.b e.middle
  last : CursorAt L v π 257 13032 0 e.j
  cs₀ : Captured L v 153 e.first.block.challenges
  cs₁ : Captured L v 205 e.middle.block.challenges
  cs₂ : Captured L v 257 e.last.challenges
theorem history {token : ByteArray} {e : Execution} {goal : FE2} {initial : Digest × Array Packed674.Sample} {eq : Equation}
    (h : View π front v) {i j : Cursor} (run : Trial.Run token L i j c goal initial eq e)
    (anchor : Anchored L e.v.st) (a : CursorAt L v π 153 4056 0 e.v) :
    HistoryAt L v π e := by
  have sf := schedule_fit
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := run.stages
  obtain ⟨l₀,b₀,h₁,a₁⟩ := early_trace h first rfl (by decide) (by decide) (by decide)
    anchor sf.first sf.left a
  change CursorAt L v π 205 8928 0 e.i at a₁
  obtain ⟨l₁,b₁,_,a₂⟩ := early_trace h middle rfl (by decide) (by decide) (by decide)
    h₁ sf.middle sf.right a₁
  change CursorAt L v π 257 13032 0 e.j at a₂
  obtain ⟨_,_,_,_,_,fold,_⟩ := last.fold
  exact ⟨a,by rw [ex]; exact b₀,a₁,by rw [ey]; exact b₁,a₂,l₀,l₁,(folds_trace h fold.run (by decide) (by decide) sf.last a₂).1⟩
theorem HistoryAt.captured {stmt : Digest} {e : Execution} {pi : Proof} (h : HistoryAt L v π e)
    (same : target (PrivateEntry.replayPrefix stmt pi) = target v) : ∀ k, Captured L (PrivateEntry.replayPrefix stmt pi) (startAt k) (Input.blocks e k) := by
  intro k
  unfold Captured Queried
  rw [same]
  fin_cases k
  · exact h.cs₀
  · exact h.cs₁
  · exact h.cs₂
end Packed674.Columns14.SharedChain
end
end
section
section ScopePrivateExecuted
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold in
def LoadedChallenges (c : Digest) (pi : Proof) (L : Log) (e : BEEP.Execution) : Prop :=
  ∀ s : St, pi.size ≤ 8*outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c pi L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL pi.size) →
    let t := semXIR (crTape c pi L) SharedChain.stage s
    X.Inv t.M ∧ (∀ k, Challenges k (Input.blocks e k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z
theorem load_challenges {c : Digest} {pi : Proof} {L : Log} {e : BEEP.Execution}
    (room : 19638 ≤ pi.size) (clean : ¬FullBad L)
    (history : ∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) :
    LoadedChallenges c pi L e := by
  intro s hp hq ht hs hz slot
  exact SharedChain.stage_sem c pi L s hp hq ht hs hz slot room clean (Input.blocks e) history
open Lvm6.V in
def Executed (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  19638 ≤ pi.size ∧
  ∃ logical front a st u initial, ∃ last : NS, ∃ r : Compact.Result × Internal.Extra, ∃ eq e,
    Internal.unpack vk c pi = some logical ∧ Internal.expand logical = some front ∧
    front.size = Internal.logicalSize ∧
    Internal.matchesHeader vk c front = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Trial.trialSeed .first)
      {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768} initial u ∧
    SharedChain.View logical front (logicalPrefix logical front) ∧
    SharedChain.target (replayPrefix c pi) = SharedChain.target (logicalPrefix logical front) ∧
    let x := Internal.frontClaim r front
    Packed674.Wire.Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧ liveOk = true ∧
    Internal.capture c front last.acc.reverse = some (r,[]) ∧
    Trial.Run (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768}
      u {u with st := last.st,pending := last.buf} x.v initial eq e ∧
    SharedChain.At L (logicalPrefix logical front) 152 last.st ∧
    SharedChain.HistoryAt L (logicalPrefix logical front) logical e ∧
    (∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) ∧
    LoadedChallenges c pi L e ∧
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 x eq = eq.required
attribute [local irreducible] Compact.eval liveOk Internal.expand Internal.unpack Trial.trialOpening14 Internal.capture Internal.schedule P17B Lvm6.V.driveN Trial.trialSeed Internal.OpeningTrace project14 Internal.frontClaim Internal.verify
theorem executed {L : Log} {vk c : Digest} {pi : Proof}
    (valid : layout vk c pi = true) (accepted : (Internal.verify vk c pi).runLog L = some true)
    (clean : ¬FullBad L) : Executed L vk c pi := by
  obtain ⟨_,logical,restore,run⟩ := Internal.unpacked accepted
  obtain ⟨room,front,a,st,u,initial,expand,size,hdr,q₀,q₁,anchor,seeded,rest⟩ := Internal.start_ok run
  obtain ⟨last,r,eq,t,anchored,walk,off,empty,live,capture,opened,check⟩ := Internal.after_seed rest
  obtain ⟨len,same,_⟩ := layout_spec valid restore expand
  have trace := Internal.opening_trace opened
  have al := anchored (BEEP.TrialProof.seed_run seeded anchor).1
  let i : Packed674.Wire.Cursor := {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768}
  let l := {u with st := last.st,pending := last.buf}
  have first : BEEP.TrialProof.Seeded L 0 initial i u := ⟨seeded,anchor⟩
  obtain ⟨e,run,_⟩ := Trial.execution (c := l) first al trace
  have room : 15592 ≤ logical.size := le_trans (by decide) room
  have view := SharedChain.virtual_view (π := logical) (front := front) (by omega) size
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun hn => clean (.inl hn)
  obtain ⟨mix,hv,atStart⟩ := SharedChain.starting view unique q₀ q₁ seeded walk empty al run
  have replay := SharedChain.history view run hv atStart
  have sameTarget := congrArg SharedChain.target same
  exact ⟨len,logical,front,a,st,u,initial,last,r,eq,e,restore,expand,size,hdr,q₀,q₁,
    anchor,seeded,view,sameTarget,
    al,walk,off,empty,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1,
    capture,run,mix,replay,replay.captured sameTarget,
    load_challenges len clean (replay.captured sameTarget),check⟩
end Packed674.Columns14.PrivateEntry
end ScopePrivateExecuted
section ScopePrivateBytes
namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Packed674.Wire Packed674.Columns14
variable {L : Log} {c t : Cursor}
theorem seed_logged {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (seedQuery c,d) ∧ ticket d < fee (Trial.seedPrice l) := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,_⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨by simpa only [Nat.add_assoc] using hn,i,v.st,?_,?_⟩
  · simpa only [seedQuery,Nat.add_assoc] using hi
  · cases l <;> exact pass
theorem seed_root {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) : initial.1 = seedRoot c := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,v,_,h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!),ss),v) = some (some initial,t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)
end Packed674.BEEP.TrialProof
namespace Packed674.Columns14.JointInput
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {pi logical : Proof} {k : Fin 3}
def Slices (pi logical : Proof) := 19638 ≤ pi.size ∧ PrivateEntry.sameSlices pi logical = true
theorem Slices.eq (h : Slices pi logical) (k : Fin 3) :
    pi.extract (rootOffset k) (rootOffset k+32) = logical.extract (rootOffset k+96) (rootOffset k+96+32) ∧
    (k = 2 ∨ pi.extract (highOffset k) (highOffset k+64) = logical.extract (highOffset k+96) (highOffset k+96+64)) := by
  have ok := h.2
  simp only [PrivateEntry.sameSlices,PrivateEntry.slice,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ok k (List.mem_finRange k)
theorem high_bytes (l : Fin 3) (pi : Proof) (a n : Nat)
    (len : a+16*n ≤ pi.size) (offset : a = highOffset l) (count : n = highCount l) :
    HighBytes l pi (Array.ofFn fun i : Fin n => readE (pi.extract a (a+16*n)) (16*i.val)) := by
  subst a n
  refine ⟨len,?_⟩
  intro i hi
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
  simp only [readE_slice pi (highOffset l) _ (16*i) len (by omega)]
theorem restored_high (h : Slices pi logical) (k : Fin 3) (early : k ≠ 2) :
    HighBytes k pi (BEEP.highFour (logical.extract (highOffset k+96) (highOffset k+96+64))) := by
  rw [← (h.eq k).2.resolve_left early]
  exact high_bytes k pi (highOffset k) 4 (le_trans (by fin_cases k <;> decide) h.1) rfl (ite_eq_right early).symm
theorem restored_root (h : Slices pi logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k+96) :
    RootBytes k pi (seedRoot u) := by
  refine ⟨⟨{u with pi := pi,k := rootOffset k},rfl,rfl,?_,?_⟩⟩
  · change rootOffset k + 32 ≤ pi.size
    exact le_trans (by fin_cases k <;> decide) h.1
  · simp only [seedRoot,hu,off,(h.eq k).1]
end Packed674.Columns14.JointInput
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine Machine.PolyLog
open Reader (PartialOpening rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {i j c t : Cursor} {s z : PartialOpening} {k next : Fin 3}
  {e : BEEP.Early} {π logical : Proof}
theorem EarlyAt.layout (h : EarlyAt L k next s z i j c t e)
    (restore : JointInput.Slices π logical) (a : Anchored L c.st)
    (file : c.pi = logical) (offset : c.k + 816 = JointInput.highOffset k+96)
    (early : k ≠ 2) (link : JointInput.highOffset k + 64 = JointInput.rootOffset next) :
    JointInput.HighBytes k π e.tail ∧ JointInput.RootBytes next π z.next.1 ∧
    t.pi = logical ∧ Anchored L t.st ∧ t.k = c.k + (if k = 0 then 4872 else 4104) := by
  obtain ⟨u,v,fold,read,seed⟩ := h.link
  obtain ⟨au,pu,ku,_⟩ := BEEP.TrialProof.folds_run fold.run a
  obtain ⟨_,high,_,hv⟩ := take_ok read
  have off : u.k = JointInput.highOffset k+96 := ku.trans offset
  have fv : v.pi = logical := by rw [hv]; exact pu.trans file
  have ov : v.k = JointInput.rootOffset next+96 := by rw [hv]; dsimp; omega
  have root := JointInput.restored_root restore v fv ov
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨aw,pw,kw,_⟩ := BEEP.TrialProof.seed_run seed.source.1 seed.source.2
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok h.group
  refine ⟨?_,root,?_,⟨_,h.auth.finish.extend _,mem⟩,?_⟩
  · have hi := JointInput.restored_high restore k early
    rw [pu,file,off] at high
    unfold BEEP.Early.tail BEEP.highFour
    rw [high]
    exact hi
  · obtain ⟨n,auth⟩ := h.auth.run
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    rw [pt,← fv,← pw]
    exact (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).1
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [hv] at kw
    change e.request.cursor.k = u.k + 64 + 136 at kw
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    have step := (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).2.1
    fin_cases k
    · change e.groupStart.k = e.request.cursor.k + 8 + 15*256 at step
      change t.k = c.k + 4872
      omega
    · change e.groupStart.k = e.request.cursor.k + 8 + 12*256 at step
      change t.k = c.k + 4104
      omega
    · contradiction
structure Bytes (L : Log) (π : Proof) (initial : Digest × Array Sample) (e : BEEP.Execution) : Prop where
  root₀ : JointInput.RootBytes 0 π initial.1
  root₁ : JointInput.RootBytes 1 π e.a.1.1
  root₂ : JointInput.RootBytes 2 π e.b.1.1
  high₀ : JointInput.HighBytes 0 π e.first.tail
  high₁ : JointInput.HighBytes 1 π e.middle.tail
  high₂ : Source 2 π L e.poly
theorem Run.layout {initial : Digest × Array Sample} {target : FE2} {eq : Equation}
    {exec : BEEP.Execution} (clean : ¬FullBad L) (h : Run (π.extract tokenAt (tokenAt+32)) L i j c target initial eq exec)
    (restore : JointInput.Slices π logical) (seed : BEEP.TrialProof.Seeded L 0 initial i j)
    (fi : i.pi = logical) (oi : i.k = 3864)
    (a : Anchored L c.st) (file : c.pi = logical) (offset : c.k = 4000) :
    Bytes L π initial exec := by
  have root := JointInput.restored_root (k := 0) restore i fi oi
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨_,_,_,hu⟩ := take_ok h.answers
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok h.mix
  have au : Anchored L exec.u.st := by rw [hu]; exact a
  have av : Anchored L exec.v.st := ⟨_,au.extend _,mem⟩
  rw [hu] at pv kv
  change exec.v.k = c.k + 48 + 8 at kv
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := h.stages
  obtain ⟨high₀,root₁,pw,aw,kw⟩ := first.layout restore av (pv.trans file)
    (by change _ = 4872; omega) (by decide) rfl
  change exec.i.k = exec.v.k + 4872 at kw
  obtain ⟨high₁,root₂,pz,az,kz⟩ := middle.layout restore aw pw
    (by change _ = 9744; omega) (by decide) rfl
  change exec.j.k = exec.i.k + 4104 at kz
  obtain ⟨d,ss,high,raw,v,fold,read,cur,logged,_,poly,_⟩ := last.fold
  refine ⟨root,by rw [ex]; exact root₁,by rw [ey]; exact root₂,high₀,high₁,?_⟩
  unfold BEEP.Execution.poly
  rw [poly]
  have source := Internal.source_tail (le_trans (by decide) restore.1) clean logged
  rw [Source,ite_eq_left rfl] at source ⊢
  obtain ⟨len,nd,j,sz,tok,data⟩ := source
  refine ⟨len,nd,j,sz,tok,fun i hi => (data i hi).trans ?_⟩
  unfold highE tailPoly terminalPad rawTail
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  simp only [hi,ite_true]
end Packed674.Columns14.Trial
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm.FS Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
attribute [local irreducible] Internal.verify layout Internal.unpack Internal.expand
  Internal.frontClaim Internal.capture SharedChain.stage
theorem accepted_inputs {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Lvm6.Cert.isB pi = true) (accepted : (dispatch vk c pi).runLog L = some true)
    (clean : ¬FullBad L) :
    19638 ≤ pi.size ∧ ∃ initial e, Trial.Bytes L pi initial e ∧
      Input.TrialCaptured c pi L e ∧ LoadedChallenges c pi L e := by
  obtain ⟨_,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨len,logical,front,a,st,u,initial,last,r,eq,e,dec,exp,_,_,_,_,anchor,
    seeded,_,_,al,_,_,_,_,_,run,_,_,history,loads,_⟩ := executed valid ok clean
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid dec exp).2.2⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  exact ⟨len,initial,e,Trial.Run.layout clean run slices ⟨seeded,anchor⟩ rfl rfl al pu ku,
    history,loads⟩
end Packed674.Columns14.PrivateEntry
end ScopePrivateBytes
end
section
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {p : Nat} {s : Digest}
theorem At.prev (a : At L v (p+1) s) :
    ∃ d, fmPrev (target v) zeroDL L p = some d ∧ (target v p d,s) ∈ L := by
  have h := a.answer
  rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at h
  obtain ⟨d,hd,found⟩ := h
  obtain ⟨⟨q,x⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target v p d at same
  subst q
  exact ⟨d,hd,List.mem_of_find?_eq_some eq⟩
theorem size_target (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span p)).size ≤ queryCap := by
  have limit := (span_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append,h,piece,ByteArray.size_extract]
  unfold queryCap
  omega
variable {L t : Log} {v : Proof} {p : Nat} {s : Digest}
structure Trail (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q,s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target v i d,a) ∧ fmAns (target v) zeroDL L i = some a
attribute [local irreducible] span
theorem At.trail (a : At L v p s)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target v p s) t ∧ Trail L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d,prev,mem⟩ := a.prev
    rw [target,ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target,ite_eq_left rfl] at mem
      refine ⟨_,.start mem ver (size_target v 1 s),rfl,⟨_,rfl⟩,?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d,s,rfl,a.answer⟩
    | succ p =>
      obtain ⟨t,h,tr⟩ := ih (s := d) ⟨a.unique,Nat.succ_pos _,prev⟩
      refine ⟨_,.next h mem (size_target v _ s),congrArg Nat.succ tr.len,⟨_,rfl⟩,?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p+1
      · rw [List.getElem?_append_left (by rw [List.length_reverse,tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p+1 := by omega
        subst i
        refine ⟨d,s,?_,a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse,tr.len]),List.length_reverse,
          tr.len,Nat.sub_self]; rfl
theorem Trail.pieces {R : Log} {w : Proof} {q : Nat} {d : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span i) = piece w (span i) := by
  obtain ⟨x,y,h,_⟩ := a.data i hi
  obtain ⟨z,u,g,_⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  have eq := g.1
  rw [target,target,ite_eq_right lo.ne',ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2
variable {L t : Log} {p : Nat} {s : Digest} {v : Proof}
    {k : Fin 3} {b : BEEP.Block} {c u : Packed674.Wire.Cursor} {ss : Array Packed674.Sample}
theorem At.trail_for (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail L v t p s := by
  obtain ⟨t,h,tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t,?_,tr⟩
  rw [target,ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap
theorem At.fold_history (a : At L v (JointDomain.blockAt k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail L v t (JointDomain.blockAt k) c.st := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout
  obtain ⟨x,n,hx,hn,e,_⟩ := h.payload
  rw [e,empty,ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append,ByteArray.size_append,hx,hn,
    show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide
variable {L t : Log} {q : ByteArray} {n p m : Nat} {s d : Digest} {v : Proof}
theorem prior_at (clean : ¬FullBad L) (a : At L v (p+1+1) d) (h : (digestBytes s,d) ∈ L) :
    At L v (p+1) s := by
  obtain ⟨z,e,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target v (p+1) z = digestBytes s at eq
  rw [target,ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique,by omega,e⟩
theorem at_draw (clean : ¬FullBad L) {x : Draw n} (fin : BEEP.Finish L q d x)
    (a : At L v (p+n) d) (i : Fin n) : At L v (p+i.val+1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [BEEP.Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [BEEP.Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p+1) fin.2 (by rwa [show p+1+(n+1) = p+(n+1+1) by omega]) 0
        have g := fin.2
        rw [BEEP.Finish] at g
        exact prior_at clean h g.1
    | succ i =>
      have h := ih (p := p+1) fin.2 (by rwa [show p+1+n = p+(n+1) by omega]) i
      rw [Fin.val_succ,show p+(i.val+1)+1 = p+1+i.val+1 by omega]
      exact h
theorem Trail.drawsAt (h : Trail L v t m s) (clean : ¬FullBad L) {x : Draw n}
    (fin : BEEP.Finish L q d x) (a : At L v (p+n) d) (hi : p+n ≤ m) :
    Machine.Chain.drawsAt t p n = x := by
  funext i
  obtain ⟨z,u,hz,hu⟩ := h.data (p+i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw clean fin a i).answer)
  rw [Machine.Chain.drawsAt,hz,e]
  rfl
theorem Trail.seedBuffer (h : Trail L v t m s) (hi : p+30 < m) :
    Machine.Chain.seedBuffer t p = (piece v (span (p+30))).extract 0 96 := by
  obtain ⟨z,u,hz,_⟩ := h.data (p+30) hi
  rw [Machine.Chain.seedBuffer,hz,Option.getD_some,target,ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]
variable {L t : Log} {q : ByteArray} {p m : Nat} {s : Digest} {v : Proof}
variable {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
theorem Trail.samplesAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (p+30) u.st)
    (buf : (piece v (span (p+30))).extract 0 96 = u.pending) :
    Machine.Chain.samplesAt t p = initial.2 := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := BEEP.TrialProof.seed_capture run anchor
  rw [Machine.Chain.samplesAt,h.drawsAt clean fin a hi.le,h.seedBuffer hi,buf,samples]
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
def rootAt (t : Log) (k : Fin 3) : Digest :=
  let q := queryAt t (JointDomain.seedAt k)
  win q (q.size-40)
def dataAt (pre t : Log) (k : Fin 3) := JointDomain.Seed.seedData k pre (rootAt t k)
theorem Trail.seed_query (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 ≤ m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (p+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Packed674.Wire.seedQuery c := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,query,_,fin,_⟩ := BEEP.TrialProof.seed_capture run anchor
  obtain ⟨z,d,hz,hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p,hz⟩))
  have sub : (target v p z,d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,hz,Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query
theorem Trail.rootAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : JointDomain.seedAt k+30 ≤ m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (JointDomain.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    SharedChain.rootAt t k = initial.1 := by
  have size := (BEEP.TrialProof.seed_logged seed.source.1).1
  simp only [SharedChain.rootAt,h.seed_query clean hi seed a eq hist,Packed674.Wire.seed_suffix c size,
    BEEP.TrialProof.seed_root seed.source.1]
def sampleOffset : Fin 3 → Nat := ![3904,4976,9848]
def virtualSamples : Fin 3 → Nat := ![160,5664,10536]
theorem sample_span (k : Fin 3) :
    (span (JointDomain.seedAt k+30)).1 = virtualSamples k ∧ 96 ≤ (span (JointDomain.seedAt k+30)).2 := by
  fin_cases k <;> decide +kernel
variable {π v front : Proof} {L t : Log} {m : Nat} {s : Digest} {k : Fin 3}
    {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
theorem sample_piece (h : View π front v) (k : Fin 3) :
    (piece v (span (JointDomain.seedAt k+30))).extract 0 96 =
      π.extract (sampleOffset k) (sampleOffset k + 96) := by
  obtain ⟨eq,size⟩ := sample_span k
  rw [piece,eq,ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 3904 4000 (by decide) (by decide) (by decide)
  · exact h.disk 4976 5072 (by decide) (by decide) (by decide)
  · exact h.disk 9848 9944 (by decide) (by decide) (by decide)
theorem Trail.seed_samples (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : JointDomain.seedAt k+30 < m) (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (JointDomain.seedAt k+30) u.st)
    (buf : u.pending = π.extract (sampleOffset k) (sampleOffset k+96)) :
    Machine.Chain.samplesAt t (JointDomain.seedAt k) = initial.2 :=
  h.samplesAt clean hi seed a ((sample_piece view k).trans buf.symm)
end
end Packed674.Columns14.SharedChain
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (trial_frozen_sub capped_entry Base)
open PackedTable Table
theorem target_separate {v : Proof} (hv : 15592 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    ¬ IsMerkleSize (target v p s).size := by
  apply not_merkle_of_aligned
  obtain ⟨_,div,_⟩ := span_valid p
  have cap := live_span p
  rw [target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,piece,ByteArray.size_extract]
  omega
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}
theorem Trail.frozen (h : Trail L v t m s) (clean : ¬FullBad L) (hi : JointDomain.seedAt k+30 ≤ m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (JointDomain.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : TrialRoot (tree k) L initial.1 j) :
    frozenPrefix pre (SharedChain.rootAt t k) = L.take (j.val+1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine trial_frozen_sub entry eq ?_
  obtain ⟨d,mem⟩ := queryAt_mem (t := t) (p := JointDomain.seedAt k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (BEEP.TrialProof.seed_logged seed.source.1).1
  obtain ⟨x,y,hxy⟩ := entry.query
  have large : i < L.length := by rw [eq,List.length_append]; omega
  have get' : L[i].1 = Packed674.Wire.seedQuery c := by simp only [eq,List.getElem_append_left lt,get]
  have present : (Trial.pair (tree k) 1 x y,Packed674.Wire.seedRoot c) ∈ L := by
    rw [← BEEP.TrialProof.seed_root seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val,j.isLt,hxy⟩
  have early := Packed674.Wire.seed_before c size (capped_entry hist mem) clean ⟨i,large⟩ get' present
  rw [← BEEP.TrialProof.seed_root seed.source.1] at early
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z,by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega
theorem Trail.dataAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : JointDomain.seedAt k+30 ≤ m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (JointDomain.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : TrialRoot (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1) :
    SharedChain.dataAt pre t k = JointDomain.Seed.rowsBefore L k r initial.1 := by
  funext i
  unfold SharedChain.dataAt JointDomain.Seed.seedData JointDomain.Seed.rowsBefore
  rw [h.frozen clean hi seed a eq hist entry,h.rootAt clean hi seed a eq hist,cut]
end
end Packed674.Columns14.SharedChain
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Machine.Chain (digestAt pairAt challengesAt delta)
open Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s : Digest} {v : Proof}
theorem Trail.digestAt (h : Trail L v t m s) (hi : p < m) {d : Digest}
    (a : fmAns (target v) zeroDL L p = some d) : Machine.Chain.digestAt t p = d := by
  obtain ⟨z,u,hz,hu⟩ := h.data p hi
  rw [Machine.Chain.digestAt,hz,Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)
theorem Trail.pairAt (h : Trail L v t m s) (hi : p+1 < m) {ab : FE2 × FE2}
    (a : Queried L v p ab) : Machine.Chain.pairAt t p = ab := by
  obtain ⟨d,e,hd,he,ha,hb⟩ := a
  rw [Machine.Chain.pairAt,h.digestAt (by omega) hd,h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)
theorem Trail.challengesAt (h : Trail L v t m s) (hi : p+17 ≤ m)
    {cs : Array (FE2 × FE2)} (a : Captured L v p cs) : Machine.Chain.challengesAt t p = cs := by
  apply Array.ext
  · rw [Machine.Chain.challengesAt,Array.size_ofFn,a.1]
  intro i _ hi'
  let j : Fin 4 := ⟨i,by rw [← a.1]; exact hi'⟩
  have small : delta j.val ≤ 15 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p+delta j.val) (by omega) (a.2 j)
  simp only [Machine.Chain.challengesAt,Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Packed674.Wire.Cursor}
    {j : Fin L.length} {root : Digest} {b : BEEP.Block} {st z : Packed674.Wire.State} {e : Early}
def highAt (t : Log) (l : Fin 3) := (queryAt t (JointDomain.seedAt l)).extract 32 96
theorem Trail.highAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : JointDomain.seedAt l+30 ≤ m)
    (seed : ∃ i w, BEEP.TrialProof.Folded L k st c i e.block e.ss e.y ∧
      Packed674.Wire.Success L (Packed674.Wire.takeBytes 64) i e.high w ∧ BEEP.TrialProof.Seeded L l z.1 w e.request.cursor)
    (a : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    SharedChain.highAt t l = e.high := by
  obtain ⟨i,w,fold,read,run⟩ := seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,sz,hw⟩ := Packed674.Wire.take_ok read
  have pen : w.pending = e.high := by rw [hw]; exact (congrArg (· ++ e.high) empty).trans ByteArray.empty_append
  have size : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [SharedChain.highAt,h.seed_query clean hi run a eq hist,Packed674.Wire.seedQuery,
    ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pen]
  change ((e.high ++ _) ++ _).extract 0 64 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
def messageAt (k : Fin 3) (x : JointDomain.Position k → Word) (pre t : Log) : Tup E2 4 :=
  JointDomain.Seed.select x (dataAt pre t k) (samplesAt t (JointDomain.seedAt k)).toList
attribute [local irreducible] JointDomain.Seed.select JointDomain.Seed.rowsBefore samplesAt dataAt
theorem Trail.messageAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : JointDomain.seedAt k+30 ≤ m)
    (seed : BEEP.TrialProof.Seeded L k initial c u) (a : At L v (JointDomain.seedAt k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : TrialRoot (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1)
    (x : JointDomain.Position k → Word) (samples : Machine.Chain.samplesAt t (JointDomain.seedAt k) = initial.2) :
    SharedChain.messageAt k x pre t = JointDomain.Seed.select x (JointDomain.Seed.rowsBefore L k r initial.1) initial.2.toList := by
  rw [SharedChain.messageAt,h.dataAt clean hi seed a eq hist entry cut,samples]
end
end Packed674.Columns14.SharedChain
end
end
section
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open Packed674.Shared.PrivateGrid Packed674.Columns14.Internal
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section
def privateBytes (vk : Digest) (t : Log) : ByteArray :=
  restoredHeader vk ((queryAt t 1).extract 32 88)
def privateHeader (vk : Digest) (t : Log) : Hdr :=
  hdrView P17B (hdrBytesB (privateBytes vk t ++ ByteArray.mk (Array.replicate 720 0)))
def privateStatement (vk : Digest) (t : Log) : Digest :=
  Lvm.digestAt (privateBytes vk t) 24
attribute [local irreducible] checkedData Unified.Terminal.liveOk
def privateChoose (x : Hdr) (stmt : Digest) (s : Stack) : List Ev → Nat → Test :=
  if valid : Unified.Terminal.liveOk = true then
    if check : checkedData.1 = true then
      if low : IsLowB s then sampleTest (frontSpec valid check x stmt s low)
      else fun _ _ => .skip
    else fun _ _ => .skip
  else fun _ _ => .skip
end
end Packed674.BEEP.Grid
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.CompactB
open Machine BEEP.Grid
open Machine.Chain (piece queryAt)
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem header_read {vk stmt st : Digest} {π front v : Proof} {L more t : Log}
    (view : View π front v) (tr : Trail L v t 32 st)
    (key : matchesHeader vk stmt front = true) :
    privateHeader vk (more ++ t) = headerView front ∧
    privateStatement vk (more ++ t) = stmt := by
  obtain ⟨d,y,get,_⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  have hdr : privateBytes vk (more ++ t) = front.extract 0 120 := by
    rw [privateBytes,queryAt,BEEP.Grid.lookup tr.len _ (by decide),get,Option.getD_some,
      target,ite_eq_right (by decide),piece,schedule_fit.header]
    change restoredHeader vk ((digestBytes d ++ v.extract 0 56).extract 32 88) = _
    rw [view.header,ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    change restoredHeader vk (((front.extract 0 120).extract 0 56).extract 0 56) = _
    rw [ByteArray.extract_extract]
    exact (restore_header view.hf key).symm
  rw [privateHeader,privateStatement,hdr]
  simp only [matchesHeader,Bool.and_eq_true,beq_iff_eq] at key
  exact ⟨rfl,key.1.1⟩
end Packed674.Columns14.SharedChain
end
section
section ScopePrivatePayload
namespace Packed674.Columns14.Internal
open Packed674.Machine Lvm.FS Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
variable {L : Log} (π : ByteArray)
open scoped Classical
theorem drive_replay {R : Log} {q : ByteArray} (hist : History L q R) (clean : ¬FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool, (driveN π [] schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v,hv,hr⟩ := walk_replays π schedule simple_schedule s k (drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen
end Packed674.Columns14.Internal
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (connected)
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}
theorem payload_connected :
    (List.range 150).all (fun i =>
      (span (i+2)).1 + (span (i+2)).2 == (span (i+3)).1) := by decide +kernel
theorem Trail.payload (a : Trail L v t p s) (b : Trail R w t q d)
    (hi : 152 ≤ p) : v.extract 120 4688 = w.extract 120 4688 := by
  have aux (i : Nat) (bound : i ≤ 150) :
      120 ≤ (span (i+2)).1 ∧ v.extract 120 (span (i+2)).1 = w.extract 120 (span (i+2)).1 := by
    induction i with
    | zero =>
      rw [show span (0+2) = (120,40) by unfold span; rfl]
      simp
    | succ i ih =>
      obtain ⟨le,prev⟩ := ih (by omega)
      have next := eq_of_beq (List.all_eq_true.mp payload_connected i (List.mem_range.mpr (show i < 150 by omega)))
      have data := a.pieces b (i := i+2) (by omega) (by omega)
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left le,
        Nat.max_eq_right (Nat.le_add_right ..),next] at eq
      exact ⟨le.trans ((Nat.le_add_right ..).trans next.le),eq⟩
  have pre := (aux 150 le_rfl).2
  rw [show 150+2 = 152 by rfl,schedule_fit.mix] at pre
  exact pre
theorem Trail.answer (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i < p) :
    fmAns (target v) zeroDL L i = fmAns (target w) zeroDL R i := by
  obtain ⟨x,y,h,hx⟩ := a.data i hi
  obtain ⟨z,u,g,hz⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  rw [hx,hz,g.2]
theorem Trail.state (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i ≤ p) {x y : Digest} (h : At L v i x) (g : At R w i y) : x = y := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ h.pos)
  | succ i =>
    have eq := a.answer b (i := i) hi
    exact Option.some.inj (h.answer.symm.trans (eq.trans g.answer))
theorem Trail.front_eq {vk c c' : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 152 ≤ p)
    (key : Internal.matchesHeader vk c front = true)
    (key' : Internal.matchesHeader vk c' other = true) : front = other ∧ c = c' := by
  have pre := a.payload b hi
  have head := a.pieces b (i := 1) (by decide) (by omega)
  change v.extract 0 56 = w.extract 0 56 at head
  rw [view.header,otherView.header] at head
  have hdr := (Internal.restore_header view.hf key).trans
    ((congrArg (Internal.restoredHeader vk) head).trans (Internal.restore_header otherView.hf key').symm)
  simp only [Internal.matchesHeader,Bool.and_eq_true,beq_iff_eq] at key key'
  refine ⟨?_,key.1.1.symm.trans ((congrArg (fun z : Proof => Lvm.digestAt z 24) hdr).trans key'.1.1)⟩
  have body := congrArg (fun z : Proof => z.extract (120+136-120) (4552+136-120)) pre
  rw [ByteArray.extract_extract,ByteArray.extract_extract] at body
  change v.extract (120+136) (4552+136) = w.extract (120+136) (4552+136) at body
  rw [view.body 120 4552 le_rfl (by decide) le_rfl,
    otherView.body 120 4552 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) hdr body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 120),Nat.max_eq_right (by decide : 120 ≤ 4552)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq
theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩
end
end Packed674.Columns14.SharedChain
end
end ScopePrivatePayload
section ScopePrivateFrontData
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}
structure FrontData (vk : Digest) (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Packed674.Wire.Cursor) (last : NS) (r : Compact.Result × Internal.Extra) (stmt : Digest),
    Trail L v t p s ∧ View π front v ∧ Internal.matchesHeader vk stmt front = true ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 3904 4000 ∧ At L v 152 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    Internal.capture stmt front last.acc.reverse = some (r,[]) ∧
    cl = Internal.frontClaim r front
attribute [local irreducible] Internal.capture Internal.frontClaim Internal.schedule driveN
theorem FrontData.unique {vk : Digest} {x y : FClaim} (a : FrontData vk t p x) (b : FrontData vk t p y)
    (hi : 152 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,stmt,tr,view,key,⟨q,h⟩,clean,initialFact,buf,stop,drive,read,rfl⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,stmt',ts,vs,key',⟨r,g⟩,ok,start,bj,fin,drv,res,rfl⟩ := b.source
  obtain ⟨same,rfl⟩ := tr.front_eq ts view vs hi key key'
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.payload ts hi
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 3904 4000 (by decide) (by decide) (by decide),
      ← vs.seed 3904 4000 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 40 136) pre
    rw [ByteArray.extract_extract,ByteArray.extract_extract] at eq
    exact eq
  have beginEq : BEEP.Grid.privateStart u = BEEP.Grid.privateStart j := by rw [BEEP.Grid.privateStart,BEEP.Grid.privateStart,seed,msg]
  have left := (Internal.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Internal.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq] at res
  rw [res.1]
end
end Packed674.Columns14.SharedChain
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (digestAt)
open Packed674.Wire
def firstWeightAt (vk : Digest) (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData vk t t.length cl then
    let r := Packed674.Wire.fieldOf (digestAt t 152)
    (initialWeight h.choose r, firstBatch h.choose.v.toE2 ((queryAt t 152).extract 32 80) r)
  else (0,0)
variable {L t : Log} {π front v : Proof} {n : Nat} {s d st : Digest} {q : ByteArray}
  {initial : Digest × Array Packed674.Sample} {u : Cursor} {last : NS} {r : Compact.Result × Internal.Extra}
  {e : Execution} {eq : Equation}
theorem first_seed (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ (front.extract 0 120).extract 0 56,st) ∈ L)
    (seeded : Success L (Trial.trialSeed .first) {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} initial u) :
    At L v 32 u.st ∧ u.pending = π.extract 3904 4000 := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 56,st) ∈ L
    rwa [h.header]) sf.header
  have q : Packed674.Wire.seedQuery {pi := π,st,k := Internal.packedSize,path := Internal.packedSize+13768} =
      digestBytes st ++ piece v (120,40) := by
    simp only [Packed674.Wire.seedQuery,Internal.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract]
    exact congrArg (digestBytes st ++ ·) (h.seed 3864 3904 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨seed _ sf.seed beginAt,bp⟩
theorem first_weight {vk stmt : Digest} (key : Internal.matchesHeader vk stmt front = true)
    {token : ByteArray} (tr : Trail L v t n s) (hi : 153 ≤ n) (hist : History L q t)
    (clean : ¬FullBad L) (view : View π front v)
    (seedAt : At L v 32 u.st) (buf : u.pending = π.extract 3904 4000)
    (stop : At L v 152 last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (cap : Internal.capture stmt front last.acc.reverse = some (r,[]))
    (empty : last.buf.isEmpty = true)
    {i : Cursor} (run : Trial.Run token L i
      u {u with st := last.st,pending := last.buf} (Internal.frontClaim r front).v initial eq e)
    (history : HistoryAt L v π e) :
    let x := Internal.frontClaim r front
    firstWeightAt vk t = (initialWeight x eq.lambda.toE2,
      (Reader.start initial x.v e.answers eq.lambda).target.toE2) := by
  intro x
  have fd : FrontData vk t t.length x := by
    rw [tr.len]
    exact ⟨L,v,π,front,s,u,last,r,stmt,tr,view,key,⟨q,hist⟩,clean,seedAt,buf,stop,drive,cap,rfl⟩
  have ex : ∃ cl, FrontData vk t t.length cl := ⟨_,fd⟩
  obtain ⟨z,a,get,ans⟩ := tr.data 152 hi
  have same : a = e.v.st := Option.some.inj (ans.symm.trans history.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨152,get⟩))
  obtain ⟨_,read,_,field,_⟩ := group_ok run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have msg : target v 152 z = (groupSeg e.u e.v).query :=
    congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read same)
  obtain ⟨_,content,sz,hu⟩ := take_ok run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have payload : (groupSeg e.u e.v).query.extract 32 80 = e.answers := by
    rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),
    queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  simp only [msg,same,field,payload]
  exact Prod.ext rfl (initialBatch _ _ _).symm
end
end Packed674.Columns14.SharedChain
end
end ScopePrivateFrontData
end
