import PackedBundle0348
import PackedBundle0339
import PackedBundle0341
import PackedBundle0345
import PackedBundle0342
import PackedBundle0338
import Lvm6XFillG
import PackedBundle0333
import PackedBundle0301

section ScopePackedBEEPStage




namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure Seeded (L : Log) (k : Fin 3) (init : Digest × Array Packed674.Sample) (c t : Cursor) : Prop where
  source : Success L (Wire.seed (tree k)) c init t ∧ Anchored L c.st

structure Folded (L : Log) (k : Fin 3) (s : Wire.State) (c u : Cursor)
    (b : Block) (ss : Array Packed674.Sample) (y : FE2) : Prop where
  run : Success L (folds (tree k) s.1.2 s.2.1) c (b.challenges,ss,y) u
  seen : b.Observed L k
  layout : b.Layout L c u s.1.2
  seed : ∃ i j, Success L (Wire.seed (tree k)) i s.1 j ∧ Anchored L i.st ∧
    b.seed.query = Wire.seedQuery i ∧ Chain L b.seed.query ∧ Finish L b.seed.query j.st b.seed.draw
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  input : b.first.data.cs = s.1.2.toList
  output : b.last.out = ss.toList
  claim : b.claim s.2.1.toE2 = y.toE2
  size : ss.size = 9

structure Request where
  cursor : Cursor
  state : Digest

def Request.nonce (r : Request) := r.cursor.pi.extract r.cursor.k (r.cursor.k+8)
def Request.query (r : Request) := digestBytes r.state ++ r.nonce

structure Auth (L : Log) (k : Fin 3) (root : Digest) (b : Block)
    (poly : Array FE2) (rows : Array Packed674.Sample) (r : Request) : Prop where
  anchor : Anchored L r.cursor.st
  mem : (digestBytes r.cursor.st ++ r.cursor.pending,r.state) ∈ L
  draw : ∃ ps last u, Anchored L r.state ∧
    ((tree k).draw r.state r.nonce).runLog L = some (some (ps,last)) ∧ ps.length = (tree k).draws ∧
    Evidence (tree k) root L b.challenges poly ps u #[] rows

variable {L : Log} {k : Fin 3} {s z : Wire.State} {c t u : Cursor}
    {cs : Array (FE2 × FE2)} {ss : Array Packed674.Sample} {y : FE2}

theorem folded_run {i j : Cursor} (seed : Seeded L k s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (folds (tree k) s.1.2 s.2.1) c (cs,ss,y) u) :
    ∃ b, Folded L k s c u b ss y ∧ b.challenges = cs ∧ b.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples b.seed.draw j.pending := by
  obtain ⟨hi,ai⟩ := seed.source
  obtain ⟨seg,seen,query,chain,finish,exactTargets,read⟩ := seed_capture hi ai
  obtain ⟨b,observed,layout,es,input,ch,out,claim⟩ := capture h anchor seg seen (fun i => full_to_read (read i))
  subst seg cs
  exact ⟨b,⟨h,observed,layout,⟨i,j,hi,ai,query,chain,finish⟩,by rw [input]; exact read,input,out,claim,
    by rw [folds_count h,seed_size hi]⟩,rfl,query,exactTargets⟩

theorem auth_of_run {b : Block} {root : Digest} {poly : Array FE2} {bytes : Nat}
    (h : Success L (authenticate (tree k) root b.challenges poly) c (bytes,ss) t)
    (anchor : Anchored L c.st) : Anchored L t.st ∧ ∃ r : Request, r.cursor = c ∧ Auth L k root b poly ss r := by
  obtain ⟨a,_,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run h anchor
  exact ⟨a,⟨c,d⟩,rfl,anchor,mem,⟨ps,_,f,⟨_,anchor.extend _,mem⟩,draw,hl,ev⟩⟩

end
end Packed674.BEEP

end ScopePackedBEEPStage

section ScopePackedBEEPEarly


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure Early where
  block : Block
  ss : Array Packed674.Sample
  y : FE2
  high : ByteArray
  rows : Array Packed674.Sample
  r : FE2
  groupStart : Cursor
  request : Request

def Early.samples (e : Early) := (e.ss ++ e.rows).toList
def Early.tail (e : Early) := highFour e.high
def Early.mixed (e : Early) (k : Fin 3) (ts : Array Term) :=
  mix (Basis.bits k) e.r e.tail e.y ts e.samples

structure EarlyRun (L : Log) (k : Fin 3) (s z : Wire.State) (c t : Cursor) (e : Early) : Prop where
  fold : ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v
  seedLink : ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
    Success L (Wire.seed (if tree k == .first then .middle else .last)) v z.1 e.request.cursor
  auth : Auth L k s.1.1 e.block s.2.2.2.2.2 e.rows e.request
  group : Success L (Wire.group (9+(tree k).draws)) e.groupStart e.r t
  start : Anchored L e.groupStart.st
  target : z.2.1 = (e.mixed k s.2.2.2.2.1).1
  terms : z.2.2.2.2.1 = (e.mixed k s.2.2.2.2.1).2.1
  alphas : z.2.2.2.1.toList = s.2.2.2.1.toList ++ e.block.alphas
  authLink : ∃ n, Success L (authenticate (tree k) s.1.1 e.block.challenges s.2.2.2.2.2)
    e.request.cursor (n,e.rows) e.groupStart

variable {L : Log} {k l : Fin 3} {s z : Wire.State} {c t : Cursor}

def Early.Seeds (e : Early) (L : Log) (k l : Fin 3) (s z : Wire.State) (c : Cursor) (q : ByteArray) :=
  ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
    Seeded L l z.1 v e.request.cursor ∧ q = Wire.seedQuery v

theorem early_run {i j : Cursor} (hk : k ≠ 2) (nextLayer : (if tree k == .first then Layer.middle else .last) = tree l)
    (seed : Seeded L k s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (stage (tree k) s) c (.yield z) t) :
    ∃ e, EarlyRun L k s z c t e ∧ e.block.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples e.block.seed.draw j.pending ∧
      ∃ u v, Folded L k s c u e.block e.ss e.y ∧ Success L (takeBytes 64) u e.high v ∧
        Seeded L l z.1 v e.request.cursor ∧ Anchored L t.st := by
  have ne : tree k ≠ .last := by fin_cases k <;> first | decide | contradiction
  obtain ⟨cs,ss,y,u,high,v,w,bytes,rows,p,r,b,acc,fold,read,seeded,auth,g,loop,eq⟩ :=
    transition ne h
  obtain ⟨block,cap,ch,pin,vals⟩ := folded_run seed anchor fold
  subst cs
  obtain ⟨au,_⟩ := folds_run fold anchor
  have av : Anchored L v.st := by rw [(take_ok read).2.2.2]; exact au
  have seedLink := seeded
  rw [nextLayer] at seeded
  have aw := (seed_run seeded av).1
  obtain ⟨ap,req,hreq,checked⟩ := auth_of_run auth aw
  rw [← hreq] at seedLink
  have mem := (group_ok g).2.1
  have et := combine_state loop
  have ea := combine_eq hk loop
  subst t acc
  refine ⟨⟨block,ss,y,high,rows,r,p,req⟩,⟨⟨u,v,cap,read⟩,⟨u,v,cap,read,seedLink⟩,checked,g,ap,?_,?_,?_,⟨bytes,by rw [hreq]; exact auth⟩⟩,
    pin,vals,u,v,cap,read,⟨by rw [hreq]; exact ⟨seeded,av⟩⟩,⟨_,ap.extend _,mem⟩⟩
  · rw [eq]; rfl
  · rw [eq]; rfl
  · rw [eq]
    simp only [Array.toList_append,Array.toList_map]
    rfl

end
end Packed674.BEEP

end ScopePackedBEEPEarly

section ScopePackedBEEPSeedRead




namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {q : ByteArray} {p m : Nat} {s : Digest} {v : Proof}
variable {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}

def samplesAt (t : Log) (p : Nat) :=
  seedSamples (drawsAt t p 30) (seedBuffer t p)

theorem Trail.samplesAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (buf : (piece v (span (p+30))).extract 0 96 = u.pending) :
    Chain.samplesAt t p = initial.2 := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture run anchor
  rw [Chain.samplesAt,h.drawsAt clean fin a hi.le,h.seedBuffer hi,buf,samples]

variable (x : Position k → Word) (p : Nat)
abbrev Base := Log → ByteArray → Log → LayerState x 4

def seedFeed (f : Base x) : Feed x 4 := fun pre q t =>
  (f pre q t,(samplesAt t p).toList)

theorem seedFeed_reads {f : Base x} {state : LayerState x 4} {cs : List Packed674.Sample}
    (read : (samplesAt t p).toList = cs)
    (base : ∀ pre tail, L = pre ++ tail → History pre q t → f pre q t = state) :
    Reads x (seedFeed x p f) q t state cs L := by
  intro pre tail eq hist
  exact Prod.ext (base pre tail eq hist) read

end
end Packed674.Machine.Chain

end ScopePackedBEEPSeedRead

section ScopePackedBEEPFinal


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure FinalRun (L : Log) (s z : Wire.State) (c t : Cursor) (b : Block) (r : Request) : Prop where
  fold : ∃ ss u, Folded L 2 s c u b ss z.2.1
  terminalLink : ∃ ss u high, Folded L 2 s c u b ss z.2.1 ∧ Success L (takeBytes 2112) u high r.cursor ∧
    z.2.2.2.2.2 = Array.ofFn fun i : Fin 132 => readE high (16*i.val)
  auth : ∃ rows, Auth L 2 s.1.1 b z.2.2.2.2.2 rows r
  size : z.2.2.2.2.2.size = 132
  holds : passes b.last.out (m := 0) (fun _ => terminalPoly z.2.2.2.2.2)
  terms : z.2.2.2.2.1 = s.2.2.2.2.1
  alphas : z.2.2.2.1.toList = s.2.2.2.1.toList ++ b.alphas
  authLink : ∃ n rows, Success L (authenticate (tree 2) s.1.1 b.challenges z.2.2.2.2.2)
    r.cursor (n,rows) t

variable {L : Log} {s z : Wire.State} {c t : Cursor}

theorem final_run {i j : Cursor} (seed : Seeded L 2 s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (stage .last s) c (.yield z) t) :
    ∃ b r, FinalRun L s z c t b r ∧ b.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples b.seed.draw j.pending := by
  obtain ⟨cs,ss,y,u,high,v,bytes,rows,fold,read,poly,checks,auth,eq⟩ := terminal h
  obtain ⟨block,cap,ch,pin,vals⟩ := folded_run seed anchor fold
  subst cs
  obtain ⟨au,_⟩ := folds_run fold anchor
  have av : Anchored L v.st := by rw [(take_ok read).2.2.2]; exact au
  have hp : z.2.2.2.2.2.size = 132 := by rw [poly,Array.size_ofFn]
  have st : z.2.1 = y := congrArg (fun z => z.2.1) eq
  obtain ⟨_,req,hreq,checked⟩ := auth_of_run (k:=2) auth av
  rw [← hreq] at read
  refine ⟨block,req,⟨⟨ss,u,st.symm ▸ cap⟩,⟨ss,u,high,st.symm ▸ cap,read,poly⟩,
    ⟨rows,checked⟩,hp,?_,?_,?_,⟨bytes,rows,by rw [hreq]; exact auth⟩⟩,pin,vals⟩
  · rw [cap.output]
    exact terminal_passes hp (Array.all_eq_true.mpr (fun i hi => checks _ (Array.getElem_mem hi)))
  · exact congrArg (fun z => z.2.2.2.2.1) eq
  · have e := congrArg (fun z => z.2.2.2.1) eq
    rw [e]
    simp only [Array.toList_append,Array.toList_map]
    rfl

end
end Packed674.BEEP

end ScopePackedBEEPFinal

section ScopePackedExtChainBridge




namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem expand_route (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (h : (l.expand n a ps).runLog L = some (out,d)) (o : Nat) :
    Route L v (List.replicate n (o,0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    rw [h.2]; exact Route.empty
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route.blank o hb).append (ih b _ hr)

theorem draw_route {l : Layer} {a d : Digest} {ps : List Nat}
    (h : (l.draw a (piece v (o,8))).runLog L = some (some (ps,d))) :
    Route L v (draws o 8 l.extra) a d := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact Route.cons hb (expand_route l _ _ _ he _)
    · cases hr
  · cases h

theorem on_disk (h : View π front v) (a n : Nat) (lo : 6360 ≤ a) (hi : a+n ≤ 18256) :
    piece v (a+1032,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+1032+n = a+n+1032 by omega,h.disk _ _ lo (by omega) hi]

theorem high_seed {l : Layer} {initial : Digest × Array Packed674.Sample} {u : Cursor}
    {high : ByteArray} (h : View π front v) (low : 6360 ≤ o) (hi : o+200 ≤ 18256)
    (a : CursorAt L v π p o 0 c) (read : Success L (takeBytes 64) c high u)
    (seeded : Success L (Wire.seed l) u initial t) :
    Route L v (draws (o+1032) 104 29) c.st t.st ∧ t.pi = π ∧ t.k = o+200 ∧
    t.pending = π.extract (o+104) (o+200) := by
  obtain ⟨_,rfl,_,rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Wire.seedQuery {c with k := c.k+64,pending := c.pending ++ c.pi.extract c.k (c.k+64)} =
      digestBytes c.st ++ piece v (o+1032,104) := by
    rw [on_disk h _ _ low (by omega)]
    simp only [Wire.seedQuery,empty,ByteArray.empty_append,a.file,a.pos,Nat.add_zero,
      ByteArray.extract_append_extract,Nat.min_eq_left (show o ≤ o+64 by omega),
      Nat.max_eq_right (show o+64 ≤ o+64+32 by omega)]
    rw [Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  obtain ⟨route,fp,kp,bp⟩ := seed_route seeded _ _ q
  exact ⟨route,fp.trans a.file,by dsimp only at kp; rw [kp,a.pos],
    by dsimp only at bp; rw [bp,a.file,a.pos]⟩

theorem auth_route {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {r : Cursor} {n : Nat} {out : Array Packed674.Sample} {mix : FE2} {price : Nat}
    (h : View π front v) (lo : 6360 ≤ o) (hi : o+208+l.draws*rowBytes l+8 ≤ 18256)
    (early : (l == .last) = false) (anchor : Anchored L c.st)
    (file : c.pi = π) (pos : c.k = o+200) (pending : c.pending = π.extract (o+104) (o+200))
    (auth : Success L (authenticate l root cs poly) c (n,out) r)
    (grouped : Success L (Wire.group price) r mix t) :
    Route L v ([(o+1032+104,96)] ++ draws (o+1032+200) 8 l.extra ++
      [(o+1032+208,l.draws*rowBytes l+8)]) c.st t.st ∧
      Route L v ([(o+1032+104,96)] ++ draws (o+1032+200) 8 l.extra) c.st r.st ∧
      t.pi = π ∧ t.k = o+208+l.draws*rowBytes l+8 ∧ t.pending = .empty := by
  obtain ⟨_,pr,_,d,ps,_,mem,draw,_,_⟩ := auth_run auth anchor
  obtain ⟨kr,br⟩ := auth_offsets auth
  obtain ⟨_,mg,_,_,pt,kt,bt⟩ := group_ok grouped
  have head : Route L v [(o+1032+104,96)] c.st d := by
    apply Route.one
    rw [show o+1032+104 = o+104+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route L v (draws (o+1032+200) 8 l.extra) d r.st := by
    apply draw_route (ps := ps)
    rw [show o+1032+200 = o+200+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rwa [file,pos] at draw
  have tail : Route L v [(o+1032+208,l.draws*rowBytes l+8)] r.st t.st := by
    apply Route.one
    rw [show o+1032+208 = o+208+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    rw [br,early,pr,file,kr,pos] at mg
    simp only [Bool.false_eq_true,ite_false] at mg
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at mg
    rwa [show o+208+(l.draws*rowBytes l+8) = o+200+8+l.draws*rowBytes l+8 by omega]
  exact ⟨(head.append mid).append tail,head.append mid,pt.trans (pr.trans file),by rw [kt,kr,pos],bt⟩

end Packed674.Machine.Chain

end ScopePackedExtChainBridge

section ScopePackedBEEPExecution


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

structure Execution where
  answers : ByteArray
  u : Cursor
  v : Cursor
  i : Cursor
  j : Cursor
  k : Cursor
  first : Early
  middle : Early
  last : Block
  request : Request
  a : Wire.State
  b : Wire.State
  z : Wire.State

namespace Execution

def start (e : Execution) (target : FE2) (initial : Digest × Array Packed674.Sample) (eq : Equation) :
    Wire.State :=
  (initial,initialTarget target (Array.ofFn fun i : Fin 3 => readE e.answers (16*i.val)) eq.lambda,
    #[],#[],#[],#[])

def poly (e : Execution) := e.z.2.2.2.2.2

structure Run (e : Execution) (L : Log) (c : Cursor) (target : FE2) (initial : Digest × Array Packed674.Sample)
    (eq : Equation) : Prop where
  answers : Success L (takeBytes 48) c e.answers e.u
  mix : Success L (group 4) e.u eq.lambda e.v
  first : EarlyRun L 0 (e.start target initial eq) e.a e.v e.i e.first
  middle : EarlyRun L 1 e.a e.b e.i e.j e.middle
  last : FinalRun L e.b e.z e.j e.k e.last e.request
  middleSeed : e.first.Seeds L 0 1 (e.start target initial eq) e.a e.v e.middle.block.seed.query
  lastSeed : e.middle.Seeds L 1 2 e.a e.b e.i e.last.seed.query
  middleSamples : e.a.1.2 = seedSamples e.middle.block.seed.draw e.first.request.cursor.pending
  lastSamples : e.b.1.2 = seedSamples e.last.seed.draw e.middle.request.cursor.pending
  alphas : eq.alphas = e.z.2.2.2.1
  low : eq.poly = e.poly.extract 0 128
  required : eq.required.toE2 = e.z.2.1.toE2 + finalSum eq.alphas e.poly e.z.2.2.2.2.1

variable {L : Log} {c t : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {sizes : Array Nat}

theorem run {i₀ j₀ : Cursor} (seed : Seeded L 0 initial i₀ j₀) (anchor : Anchored L c.st)
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ e : Execution, e.Run L c target initial eq ∧ e.first.block.seed.query = Wire.seedQuery i₀ ∧
      initial.2 = seedSamples e.first.block.seed.draw j₀.pending := by
  obtain ⟨answers,u,v,a,b,z,i,j,k,read,g,first,middle,last,_,alphas,low,required⟩ :=
    stages_required h
  have au : Anchored L u.st := by rw [(take_ok read).2.2.2]; exact anchor
  have av : Anchored L v.st := ⟨_,au.extend _,(group_ok g).2.1⟩
  obtain ⟨e,he,pin₀,vals₀,u₁,v₁,fold₁,read₁,se,ai⟩ := early_run (k := 0) (l := 1) (by decide) rfl seed av first
  obtain ⟨f,hf,pin₁,vals₁,u₂,v₂,fold₂,read₂,sf,aj⟩ := early_run (k := 1) (l := 2) (by decide) rfl se ai middle
  obtain ⟨d,req,hd,pin₂,vals₂⟩ := final_run sf aj last
  refine ⟨⟨answers,u,v,i,j,k,e,f,d,req,a,b,z⟩,⟨read,g,he,hf,hd,
    ⟨u₁,v₁,fold₁,read₁,se,pin₁⟩,⟨u₂,v₂,fold₂,read₂,sf,pin₂⟩,vals₁,vals₂,alphas,low,?_⟩,pin₀,vals₀⟩
  rw [alphas]
  exact required

variable {e : Execution}

theorem Run.all_alphas (h : e.Run L c target initial eq) :
    eq.alphas.toList = e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas := by
  rw [h.alphas,h.last.alphas,h.middle.alphas,h.first.alphas]
  simp only [start,Array.toList_empty,List.nil_append]

theorem Run.all_terms (h : e.Run L c target initial eq) :
    e.z.2.2.2.2.1 =
      (e.middle.mixed 1 (e.first.mixed 0 #[]).2.1).2.1 := by
  rw [h.last.terms,h.middle.terms,h.first.terms]
  rfl

def finalWeight (e : Execution) (W : Weight) :=
  transmit 7 (transmit 11 W e.first.block e.first.r e.first.samples)
    e.middle.block e.middle.r e.middle.samples

theorem Run.endpoint (h : e.Run L c target initial eq) (W : Weight)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2) :
    projected e.last (e.finalWeight W) (terminalPoly e.poly) = e.z.2.1.toE2 := by
  have hp : 128 ≤ e.poly.size := by unfold poly; rw [h.last.size]; decide
  rw [finalWeight,terminal_projection W _ _ _ _ _ e.first.y e.middle.y e.first.tail e.middle.tail
    _ _ _ _ hp h.all_alphas,front,h.required,h.all_terms]
  rw [add_assoc]
  exact (congrArg (e.z.2.1.toE2 + ·) (CharTwo.add_self_eq_zero (finalSum eq.alphas e.poly
    (e.middle.mixed 1 (e.first.mixed 0 #[]).2.1).2.1))).trans (add_zero _)

end Execution
end
end Packed674.BEEP

end ScopePackedBEEPExecution

section ScopePackedBEEPLive


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

theorem LiveTranscript.execution {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    6416 ≤ pi.size ∧ ∃ (front : ByteArray) (u : Wire.Cursor) (last : NS), ∃ (initial : Digest × Array Sample), ∃ i target dot sizes eq t, ∃ exec : BEEP.Execution,
      Front.expand pi = some front ∧ Wire.Anchored L last.st ∧ FrozenRoot .first L initial.1 i ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      Front.frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ exec.Run L {u with st := last.st,pending := last.buf} target initial eq ∧
      (∃ st, BEEP.Seeded L 0 initial {pi,st,k := Front.packedSize} u ∧
        exec.first.block.seed.query = Wire.seedQuery {pi,st,k := Front.packedSize} ∧
        initial.2 = BEEP.seedSamples exec.first.block.seed.draw u.pending) ∧
      (projectWith dot eq == eq.required) = true ∧
      ∃ d, let q := digestBytes last.st ++ ((last.buf ++ pi.extract 6360 6408) ++ pi.extract 6408 6416)
           Chain L q ∧ (q,d) ∈ L ∧ Wire.ticket d < Wire.fee 4 ∧ Wire.fieldOf d = eq.lambda.toE2 := by
  obtain ⟨front,_,st,u,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨len,chain,d,hm,paid,field⟩ := Wire.opening_mix op (hl ha)
  change u.k = 6360 at hk
  change u.pi = pi at hp
  simp only [Wire.mixRequest,hk,hp] at len chain hm
  obtain ⟨exec,run,pin,vals⟩ := BEEP.Execution.run ⟨⟨seeded,anchor⟩⟩ (hl ha) op
  exact ⟨len,front,u,last,initial,i,target,dot,sizes,eq,t,exec,he,hl ha,frozen,hr,off,buf,claim,op,run,⟨st,⟨⟨seeded,anchor⟩⟩,pin,vals⟩,test,
    d,chain,hm,paid,field⟩

end Packed674.Machine

end ScopePackedBEEPLive

section ScopePackedExtPositions





namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
open BEEP Wire
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

structure RootBytes (l : Fin 3) (pi : Proof) (root : Digest) : Prop where
  bytes : ∃ u : Cursor, u.pi = pi ∧ u.k = rootOffset l ∧ u.k+32 ≤ u.pi.size ∧ seedRoot u = root

variable {L : Log} {pi : Proof} {s z : Wire.State} {c t : Cursor}

theorem early_positions {k j : Fin 3} {e : Early} (run : EarlyRun L k s z c t e)
    (anchor : Anchored L c.st) (file : c.pi = pi) (pos : c.k+816 = highOffset k)
    (next : highOffset k+64 = rootOffset j) (early : k ≠ 2) :
    HighBytes k pi e.tail ∧ RootBytes j pi z.1.1 ∧
    Anchored L t.st ∧ t.pi = pi ∧ t.k = rootOffset j + 136 + 8 + (tree k).draws * rowBytes (tree k) + 8 := by
  obtain ⟨u,v,fold,read,seeded⟩ := run.seedLink
  obtain ⟨au,pu,ku,_,_,_⟩ := folds_run fold.run anchor
  obtain ⟨len,high,_,hv⟩ := take_ok read
  have up : u.pi = pi := pu.trans file
  have uk := ku.trans pos
  have vp : v.pi = pi := by rw [hv]; exact up
  have vk : v.k = rootOffset j := by rw [hv]; change u.k+64 = _; rw [uk,next]
  have av : Anchored L v.st := by rw [hv]; exact au
  obtain ⟨ar,pr,kr,_⟩ := seed_run seeded av
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨_,pg,_⟩ := auth_run auth ar
  obtain ⟨kg,_⟩ := auth_offsets auth
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok run.group
  refine ⟨?_,⟨v,vp,vk,?_,(seed_root seeded).symm⟩,⟨_,run.start.extend _,mem⟩,
    pt.trans (pg.trans (pr.trans vp)),?_⟩
  · rw [up] at len high
    rw [Early.tail,high]
    exact high_bytes k pi u.k 4 len uk (by simp [highCount,early])
  · have := (seed_logged seeded).1
    omega
  · rw [kt,kg,kr,vk]

/-- A nonempty successful row opening has room for every consumed row.
This also accounts for the 240-byte representation of each final row. -/
theorem evidence_space {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {rows out : Array Packed674.Sample}
    (ev : Evidence l root L cs poly ps u rows out) :
    ps ≠ [] → u.k + ps.length * rowBytes l ≤ u.pi.size := by
  induction ev with
  | done => exact fun h => False.elim (h rfl)
  | @step p ps c rs ys x row cur point rd opened tl ih =>
    intro _
    obtain ⟨hk,sz,_⟩ := readRow_offsets rd
    rw [List.length_cons,Nat.add_mul,one_mul]
    by_cases empty : ps = []
    · rw [empty,List.length_nil,zero_mul]
      omega
    · have room := ih empty
      rw [(readRow_state rd).2,hk] at room
      omega

theorem final_positions {b : Block} {r : Request} (run : FinalRun L s z c t b r)
    (anchor : Anchored L c.st) (file : c.pi = pi) (pos : c.k+816 = highOffset 2) :
    HighBytes 2 pi z.2.2.2.2.2 ∧ t.pi = pi ∧ t.k = pathStart ∧ pathStart ≤ pi.size := by
  obtain ⟨ss,u,high,fold,read,poly⟩ := run.terminalLink
  obtain ⟨au,pu,ku,_,_,_⟩ := folds_run fold.run anchor
  obtain ⟨len,h,_,v⟩ := take_ok read
  have up : u.pi = pi := pu.trans file
  obtain ⟨n,rows,auth⟩ := run.authLink
  obtain ⟨_,pt,_,_,ps,w,_,_,cnt,wk,wp,ev⟩ := auth_rows auth (by rw [v]; exact au)
  have stop : t.k = pathStart := by
    rw [(auth_offsets auth).1,v]
    change u.k+2112+8+10*240 = pathStart
    rw [ku.trans pos]
    rfl
  refine ⟨?_,pt.trans (by rw [v]; exact up),stop,?_⟩
  · rw [up] at len h
    rw [poly,h]
    exact high_bytes 2 pi u.k 132 len (ku.trans pos) rfl
  · have ne : ps ≠ [] := by
      intro eq
      rw [eq,List.length_nil] at cnt
      exact (by decide : 0 ≠ (tree 2).draws) cnt
    have room := evidence_space ev ne
    rw [wk,cnt,wp] at room
    rw [← stop,(auth_offsets auth).1]
    exact room.trans_eq (congrArg ByteArray.size (show r.cursor.pi = pi by rw [v]; exact up))

end Packed674.Machine

end ScopePackedExtPositions

section ScopePackedExtChainHistory




namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire BEEP
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

def between (k : Fin 3) (o : Nat) :=
  bridge (o+816+1032) (tree k).extra ((tree k).draws*rowBytes (tree k))

structure Milestones (L : Log) (v π : Proof) (p o : Nat) (k : Fin 3) (z : Wire.State)
    (e : Early) : Prop where
  seed : ∃ w, Success L (Wire.seed (if tree k == .first then .middle else .last)) w z.1 e.request.cursor ∧
    CursorAt L v π (p+17) (o+816) 64 w
  beforeDraw : At L v (p+47) e.request.cursor.st
  draw : At L v (p+48) e.request.state
  group : At L v (p+49+(tree k).extra) e.groupStart.st

theorem early_trace {k : Fin 3} {s z : Wire.State} {e : Early}
    (h : View π front v) (run : EarlyRun L k s z c t e)
    (lo : 6360 ≤ o) (hi : o+816+208+(tree k).draws*rowBytes (tree k)+8 ≤ 18256)
    (early : (tree k == .last) = false) (anchor : Anchored L c.st)
    (fit : Fits p (four (o+1032))) (link : Fits (p+17) (between k o))
    (a : CursorAt L v π p o 0 c) :
    Captured L v p e.block.challenges ∧ Milestones L v π p o k z e ∧ Anchored L t.st ∧
    CursorAt L v π (p+17+(between k o).length) (o+816+208+(tree k).draws*rowBytes (tree k)+8) 0 t := by
  obtain ⟨u,w,fold,read,seeded⟩ := run.seedLink
  obtain ⟨pairs,au⟩ := folds_trace h fold.run lo (by omega) fit a
  obtain ⟨seed,fp,kp,bp⟩ := high_seed h (by omega) (by omega) au read seeded
  have aw : Anchored L w.st := by rw [(take_ok read).2.2.2]; exact (folds_run fold.run anchor).1
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨route,before,ft,kt,bt⟩ := auth_route (o := o+816) h (by omega) hi early (seed_run seeded aw).1
    fp kp bp auth run.group
  have both : Route L v (between k o) u.st t.st := by
    unfold between bridge
    rw [List.append_assoc,List.append_assoc]
    rw [List.append_assoc] at route
    exact seed.append route
  refine ⟨pairs,?_,⟨_,run.start.extend _,(group_ok run.group).2.1⟩,both _ link au.state,ft,kt,by simp [bt]⟩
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
    rw [show o+816+1032+104 = o+816+104+1032 by omega,on_disk h _ _ (by omega) (by omega)]
    exact mem
  · have rem := link.right
    rw [← List.append_assoc] at rem
    have result := before _ rem.left beforeDraw
    simp only [List.length_append,List.length_cons,List.length_nil,draws,List.length_replicate] at result
    rwa [show p+49+(tree k).extra = p+47+(0+1+((tree k).extra+1)) by omega]

structure ScheduleFit : Prop where
  header : span 1 = (0,840)
  seed : Fits 2 (draws 840 40 29)
  front : Fits 32 frontSpans
  mix : span 213 = (7392,56)
  first : Fits 214 (four 7448)
  left : Fits 231 (between 0 6416)
  middle : Fits 267 (four 13344)
  right : Fits 284 (between 1 12312)
  last : Fits 319 (four 17704)

theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have initialFact : Fits 0 initialSpans := f.left.left.left.left.left.left.left
  have body : Fits 32 frontSpans := f.left.left.left.left.left.left.right
  have a : Fits ((initialSpans ++ frontSpans).length+0) [(7392,56)] := by
    simpa only [Nat.zero_add,Nat.add_zero] using f.left.left.left.left.left.right
  have i : initialSpans.length = 32 := rfl
  have x := lengths.1
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  simp only [List.length_append,i,x,Nat.zero_add,Nat.add_zero] at a b d e g k
  exact ⟨initialFact.tail.head,initialFact.tail.tail,body,a.head,b,d,e,g,k⟩

theorem starting {st d : Digest} {u : Cursor} {last : V.NS}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {goal : FE2} {eq : Equation}
    (h : View π front v) (uniq : (L.map Prod.fst).Nodup) (first : (V.q0Q,d) ∈ L)
    (second : (digestBytes d ++ front.extract 0 840,st) ∈ L)
    (seeded : Success L (Wire.seed .first) {pi := π,st,k := Front.packedSize} initial u)
    (drive : ∀ k : V.NS → OProg Bool, (k last).runLog L = some true →
      (V.driveN front [] Front.schedule (Front.startState u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true) (anchor : Anchored L last.st)
    (run : e.Run L {u with st := last.st,pending := last.buf} goal initial eq) :
    At L v 213 last.st ∧ Anchored L e.v.st ∧ CursorAt L v π 214 6416 0 e.v := by
  have sf := schedule_fit
  have beginAt := at_header (v := v) uniq first (st := st) (by
    change (digestBytes d ++ v.extract 0 840,st) ∈ L
    rwa [h.header]) sf.header
  have q : Wire.seedQuery {pi := π,st,k := Front.packedSize} =
      digestBytes st ++ piece v (840,40) := by
    simp only [Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6224 ≤ 6224+32),Nat.max_eq_right (by decide : 6224+32 ≤ 6224+40)]
    exact congrArg (digestBytes st ++ ·) (h.seed 6224 6264 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,fp,kp,bp⟩ := seed_route seeded _ _ q
  change u.k = 6360 at kp
  change u.pi = π at fp
  have frontRoute := front_route h bp drive
  have entered := frontRoute _ sf.front (seed _ sf.seed beginAt)
  rw [lengths.1] at entered
  change At L v 213 last.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok run.answers
  obtain ⟨_,mem,_,_,file,pos,buf⟩ := group_ok run.mix
  have noBuf : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have query : (digestBytes last.st ++ piece v (7392,56),e.v.st) ∈ L := by
    rw [hu,content] at mem
    simp only [noBuf,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6360 ≤ 6360+48),
      Nat.max_eq_right (by decide : 6360+48 ≤ 6360+48+8)] at mem
    rw [show piece v (7392,56) = π.extract 6360 6416 from
      on_disk h 6360 56 (by decide) (by decide)]
    exact mem
  refine ⟨entered,⟨_,anchor.extend _,query⟩,entered.step sf.mix query,?_,?_,by simp [buf]⟩
  · rw [file,hu]; exact fp
  · rw [pos,hu]; change u.k+48+8 = _; rw [kp]

structure HistoryAt (L : Log) (v π : Proof) (e : Execution) : Prop where
  first : CursorAt L v π 214 6416 0 e.v
  left : Milestones L v π 214 6416 0 e.a e.first
  middle : CursorAt L v π 267 12312 0 e.i
  right : Milestones L v π 267 12312 1 e.b e.middle
  last : CursorAt L v π 319 16672 0 e.j
  cs₀ : Captured L v 214 e.first.block.challenges
  cs₁ : Captured L v 267 e.middle.block.challenges
  cs₂ : Captured L v 319 e.last.challenges

theorem history {e : Execution} {goal : FE2} {initial : Digest × Array Packed674.Sample} {eq : Equation}
    (h : View π front v) (run : e.Run L c goal initial eq)
    (anchor : Anchored L e.v.st) (a : CursorAt L v π 214 6416 0 e.v) :
    HistoryAt L v π e := by
  have sf := schedule_fit
  obtain ⟨l₀,b₀,h₁,a₁⟩ := early_trace h run.first (by decide) (by decide) (by decide)
    anchor sf.first sf.left a
  change CursorAt L v π 267 12312 0 e.i at a₁
  obtain ⟨l₁,b₁,_,a₂⟩ := early_trace h run.middle (by decide) (by decide) (by decide)
    h₁ sf.middle sf.right a₁
  change CursorAt L v π 319 16672 0 e.j at a₂
  obtain ⟨_,_,_,fold,_⟩ := run.last.terminalLink
  exact ⟨a,b₀,a₁,b₁,a₂,l₀,l₁,(folds_trace h fold.run (by decide) (by decide) sf.last a₂).1⟩

end Packed674.Machine.Chain

end ScopePackedExtChainHistory

section ScopePackedBEEPBackward


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

structure Settled (L : Log) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) (P : E2[X]) (r : Request) : Prop where
  observed : b.Observed L k
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  holds : passes b.last.out (m := 0) (fun _ => P)
  target : projected b W P = b.claim s.2.1.toE2
  draws : ∃ poly ps last u rows, Anchored L r.state ∧
    ((tree k).draw r.state r.nonce).runLog L = some (some (ps,last)) ∧ ps.length = (tree k).draws ∧
    Evidence (tree k) s.1.1 L b.challenges poly ps u #[] rows ∧
    ∀ x : Position k → Word,
      (∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat) →
      ∀ j : Position k, j.val ∈ ps → ∃ row,
        (tree k).Opened s.1.1 L j.val row ∧ RowFold.result (x j) b.challenges row = P.eval (embed (x j))

variable {L : Log} {k l : Fin 3} {s z : Wire.State} {b : Block} {W : Weight} {P : E2[X]}
    {c t : Cursor} {e : Early} {r : Request}

theorem Settled.endpoint (h : Settled L k s b W P r) (x : Position k → Word)
    (a : LayerState x 4) (hw : a.weight = W) (hc : a.claim = s.2.1.toE2) :
    (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim := by
  rw [projected_eq,endpoint_claim,hw,hc,h.target]

theorem final_settled (h : FinalRun L s z c t b r)
    (eq : projected b W (terminalPoly z.2.2.2.2.2) = z.2.1.toE2) :
    Settled L 2 s b W (terminalPoly z.2.2.2.2.2) r := by
  obtain ⟨ss,u,cap⟩ := h.fold
  obtain ⟨rows,au⟩ := h.auth
  obtain ⟨ps,last,v,anchor,draw,size,ev⟩ := au.draw
  refine ⟨cap.seen,cap.probes,h.holds,eq.trans cap.claim.symm,_,ps,last,v,rows,anchor,draw,size,ev,?_⟩
  exact fun x consistent => sampled x _ consistent ev (fun hn => False.elim (hn rfl))
    (fun _ y => eval132_spec y _ h.size)

def Early.result (e : Early) (k l : Fin 3) (T : Tup E2 4) :=
  polynomial k (interleaved l T) (highE e.tail)

def Early.event (e : Early) (k l : Fin 3) (T : Tup E2 4) (W : Weight) :=
  switchEvent (projected e.block W (e.result k l T) - e.y.toE2) (e.result k l T) e.samples

theorem EarlyRun.price (h : EarlyRun L k s z c t e) (l : Fin 3) (T : Tup E2 4) (W : Weight) :
    (e.event k l T W).card * 2^128 ≤ (9+(tree k).draws) * (2^128)^1 := by
  obtain ⟨u,v,cap,_⟩ := h.fold
  obtain ⟨ps,last,w,_,_,size,ev⟩ := h.auth.draw
  refine switch_count _ _ _ _ ?_
  have count := evidence_count ev
  simp only [Array.size_empty,size] at count
  rw [Early.samples,Array.length_toList,Array.size_append,cap.size]
  omega

theorem early_settled (h : EarlyRun L k s z c t e) (hk : k ≠ 2) (dims : Basis.bits k = 4+Basis.bits l)
    (hw : Ignores (Basis.bits k) W) (T : Tup E2 4) (p : Plan)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg e.groupStart t).Assigned L p (9+(tree k).draws) (e.event k l T W))
    (eq : transmit (Basis.bits l) W e.block e.r e.samples T = z.2.1.toE2) :
    Settled L k s e.block W (e.result k l T) e.request := by
  have safe := group_clear h.group clean live assigned
  rw [h.target] at eq
  obtain ⟨weight,holds,rows⟩ := lower_unbatch k l hk dims e.block W hw T e.r e.y e.tail
    s.2.2.2.2.1 e.ss e.rows safe eq
  obtain ⟨u,v,cap,_⟩ := h.fold
  obtain ⟨ps,last,w,anchor,draw,size,ev⟩ := h.auth.draw
  refine ⟨cap.seen,cap.probes,?_,weight.trans cap.claim.symm,_,ps,last,w,e.rows,anchor,draw,size,ev,?_⟩
  · rw [cap.output]; exact holds
  · have ne : tree k ≠ .last := by fin_cases k <;> first | decide | contradiction
    exact fun x consistent => sampled x _ consistent ev (fun _ => rows) (fun he => False.elim (ne he))

end
end Packed674.BEEP

end ScopePackedBEEPBackward

section ScopePackedExtLayout




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
open BEEP Wire
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

structure InputLayout (pi : Proof) (initial : Digest × Array Packed674.Sample) (e : Execution) : Prop where
  root₀ : RootBytes 0 pi initial.1
  root₁ : RootBytes 1 pi e.a.1.1
  root₂ : RootBytes 2 pi e.b.1.1
  high₀ : HighBytes 0 pi e.first.tail
  high₁ : HighBytes 1 pi e.middle.tail
  high₂ : HighBytes 2 pi e.poly
  stop : e.k.k = pathStart
  room : pathStart ≤ pi.size

theorem input_layout {L : Log} {pi : Proof} {st : Digest} {u : Cursor}
    {initial : Digest × Array Packed674.Sample} {e : Execution} {target : FE2} {eq : Equation}
    {last : Lvm6.V.NS}
    (seeded : Success L (Wire.seed .first) {pi,st,k := Front.packedSize} initial u)
    (start : Anchored L st) (anchor : Anchored L last.st)
    (run : e.Run L {u with st := last.st,pending := last.buf} target initial eq) :
    InputLayout pi initial e := by
  obtain ⟨_,pu,ku,_⟩ := seed_run seeded start
  change u.k = 6360 at ku
  change u.pi = pi at pu
  have root₀ : RootBytes 0 pi initial.1 := by
    refine ⟨{pi,st,k := Front.packedSize},rfl,rfl,?_,(seed_root seeded).symm⟩
    have := (seed_logged seeded).1
    exact le_trans (Nat.add_le_add_left (by decide : 32 ≤ 40) _) this
  have h := (take_ok run.answers).2.2.2
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok run.mix
  have au : Anchored L e.u.st := by rw [h]; exact anchor
  have av : Anchored L e.v.st := ⟨_,au.extend _,mem⟩
  have file : e.v.pi = pi := pv.trans (by rw [h]; exact pu)
  have offset : e.v.k+816 = highOffset 0 := by
    rw [kv,h]; change u.k+48+8+816 = _; rw [ku]; rfl
  obtain ⟨h₀,r₁,ai,pi₁,ki⟩ := early_positions (j := 1) run.first av file offset rfl (by decide)
  obtain ⟨h₁,r₂,aj,pi₂,kj⟩ := early_positions (j := 2) run.middle ai pi₁ (by rw [ki]; rfl) rfl (by decide)
  obtain ⟨h₂,_,stop,room⟩ := final_positions run.last aj pi₂ (by rw [kj]; rfl)
  exact ⟨root₀,r₁,r₂,h₀,h₁,h₂,stop,room⟩

end Packed674.Machine

end ScopePackedExtLayout

section ScopePackedExtChainCopy




namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open RowFold (Challenges challenge)
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def startAt : Fin 3 → Nat | 0 => 214 | 1 => 267 | 2 => 319
def atPair (k : Fin 3) (j : Nat) := startAt k + delta j

def pairCopies (k : Fin 3) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair k j
  let a := challenge k j
  [(true,ansB+4*p,a),(true,ansB+4*p+1,a+1),
   (true,ansB+4*(p+1),a+2),(true,ansB+4*(p+1)+1,a+2+1)]

def copies := [0,1,2].flatMap fun k : Fin 3 => (List.range 4).flatMap (pairCopies k)

def Outside (z : Nat) := ∀ k : Fin 3, z < challenge k 0 ∨ challenge k 0+16 ≤ z

theorem copies_static : copies.length = 48 ∧ copies.all (cpOK (challenge 0 0) XB.mem6B) ∧
    (copies.map fun e => e.2.2).Nodup := by decide +kernel

theorem copies_member (k : Fin 3) (j : Nat) (hj : j < 4) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies k j) : e ∈ copies := by
  have hk : k ∈ ([0,1,2] : List (Fin 3)) := by fin_cases k <;> decide
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩⟩

theorem outside_copy {z : Nat} (h : Outside z) : z ∉ copies.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [challenge] at h <;> omega

theorem low_word (d : Digest) (i : Fin 4) :
    (packBytes d.toList).getD i.val 0 =
      (Layer.little ⟨d.toArray⟩ (8*i.val) 8).toUInt64.toBitVec := by
  let b := ByteArray.mk d.toArray
  have hb : 8*i.val + 8 ≤ b.size := by
    have sz : b.size = 32 := d.size_toArray
    omega
  rw [cr_pk_getD',Layer.row_le _ _ hb,DomainLog.le8 _ _ hb]
  rfl

theorem digest_field {M : Mem} {a : Nat} {d : Digest}
    (h0 : rd M a = (packBytes d.toList).getD 0 0)
    (h1 : rd M (a+1) = (packBytes d.toList).getD 1 0) :
    Lvm6.X.rdE2 M a = Wire.fieldOf d := by
  have lo : rd M a = (Layer.little ⟨d.toArray⟩ 0 8).toUInt64.toBitVec :=
    h0.trans (low_word d 0)
  have hi : rd M (a+1) = (Layer.little ⟨d.toArray⟩ 8 8).toUInt64.toBitVec :=
    h1.trans (low_word d 1)
  unfold Lvm6.X.rdE2 Lvm.X.rdK
  rw [lo,hi]
  rfl

variable {L : Log} {v : Proof} {s : St} {I : Array Word}

theorem copied_level {k : Fin 3} {cs : Array (FE2 × FE2)}
    (answers : Answers L v s.M) (h : Captured L v (startAt k) cs)
    (put : ∀ e ∈ copies, rd (semXIR I (cpsIR copies) s).M e.2.2 = cpV I s.M e) :
    Challenges k cs (semXIR I (cpsIR copies) s).M := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 ⟨j,hj⟩
  let p := atPair k j
  have bound : p+1 < 336 := by
    have d : delta j ≤ 15 := by unfold delta; split <;> decide
    have top : startAt k ≤ 319 := by fin_cases k <;> decide
    unfold p atPair; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p+1) bound b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies k j) := put e (copies_member k j hj e he)
  have x := each (true,ansB+4*p,challenge k j) (by simp [pairCopies,p])
  have y := each (true,ansB+4*p+1,challenge k j+1) (by simp [pairCopies,p])
  have z := each (true,ansB+4*(p+1),challenge k j+2) (by simp [pairCopies,p])
  have w := each (true,ansB+4*(p+1)+1,challenge k j+2+1) (by simp [pairCopies,p])
  simp only [cpV,ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩

theorem copied (I : Array Word) {π : Proof} {e : BEEP.Execution}
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (ans : Answers L v s.M)
    (h : HistoryAt L v π e) :
    let t := semXIR I (cpsIR copies) s
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    ∀ z, regs ≤ z → Outside z → rd t.M z = rd s.M z := by
  obtain ⟨put,fr,_⟩ := cpsIR_sem I _ _ copies s hs hz copies_static.2.1 copies_static.2.2
  exact ⟨copied_level (k := 0) ans h.cs₀ put,copied_level (k := 1) ans h.cs₁ put,
    copied_level (k := 2) ans h.cs₂ put,fun z hr ho => fr z hr (outside_copy ho)⟩

end Packed674.Machine.Chain

end ScopePackedExtChainCopy

section ScopePackedHistoryFront



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
open scoped Classical

variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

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

theorem Trail.front_eq (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 213 ≤ p) : front = other := by
  have pre := a.prefix b 213 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 7392 = w.extract 0 7392 at pre
  have sub (x y : Nat) (hx : x ≤ y) (hy : y ≤ 7392) : v.extract x y = w.extract x y := by
    have eq := congrArg (fun z : Proof => z.extract x y) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hy,Nat.min_eq_right hy] using eq
  have head := sub 0 840 (by decide) (by decide)
  rw [view.header,otherView.header] at head
  have body := sub (840+136) (7256+136) (by decide) (by decide)
  rw [view.body 840 7256 le_rfl (by decide) le_rfl,
    otherView.body 840 7256 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) head body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 840),Nat.max_eq_right (by decide : 840 ≤ 7256)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq

end Packed674.Machine.Chain

end ScopePackedHistoryFront

section ScopePackedExtBegin



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def beginRoot (k : Fin 3) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime k) (tree k).prepare)

theorem beginRoot_static (k : Fin 3) (t : Nat) :
    WF (beginRoot k) ∧ LoK (beginRoot k) ∧ NoLoopT (beginRoot k) ∧ hasOut (beginRoot k) = false ∧
    sizeIR (beginRoot k) ≤ 72 ∧ cost (beginRoot k) t ≤ 72 := by
  obtain ⟨wf,lo,n,o,sz,ct,_⟩ := prime_static k t
  obtain ⟨a,b,c,d,e,f,_⟩ := prepare_static (tree k) t
  refine ⟨⟨by simp +decide [WF],wf,a⟩,⟨by simp +decide [LoK],lo,b⟩,
    ⟨trivial,n,c⟩,?_,?_,?_⟩
  · simp [beginRoot,hasOut,o,d]
  · simp [beginRoot,sizeIR,e,blkSteps]; omega
  · simp [beginRoot,cost,f,blkSteps]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem Staged.keep {M N : Mem} (st : Staged k r root M) (size : N.size = M.size)
    (fr : ∀ a, regs ≤ a → (a < RowFold.coeffBase ∨ XB.mem6B ≤ a) → rd N a = rd M a) :
    Staged k r root N := by
  have ha := (header_bounds k).2.2.2
  have hb := (header_bounds k).2.1
  refine ⟨size.symm ▸ st.mem,st.base,st.slot,
    (fr _ r.hs (.inl (by rw [st.slot]; decide))).trans st.ptr,
    fun a h => (fr _ (r.hb.trans (Nat.le_add_right ..))
      (.inr (by rw [st.base]; omega))).trans (st.index a h),
    (fr _ ha (.inl (by omega))).trans st.sep,?_⟩
  unfold storedRoot
  rw [fr _ (by omega) (.inl (by omega)),fr _ (by omega) (.inl (by omega)),
    fr _ (by omega) (.inl (by omega)),fr _ (by omega) (.inl (by omega))]
  exact st.rootWords

theorem beginRoot_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) :
    let t := semXIR (crTape c pi L) (beginRoot k) s
    Ready r ((tree k).leaf 0) t ∧ Layer.target t = Multiproof.TruncatedMerkle.lanes root ∧
      Staged k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf,lo,_⟩ := beginRoot_static k 0
  have hu : X.Inv u.M := inv_sem I wf.1 hs
  have st' : Staged k r root u.M := st.keep (size_sem ..) (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord]
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root 0 _ (prime_sem I u hu st' 0 hc)
    (by cases tree k <;> decide)
  refine ⟨?_,?_,st.keep (size_sem ..) (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [beginRoot,semXIR_seq,semXIR_seq]; exact ready
  · rw [beginRoot,semXIR_seq,semXIR_seq]; exact digest

end Packed674.Machine

end ScopePackedExtBegin

section ScopePackedHighDegree



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Whir Polynomial Basis
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

-- Adapted from #901's message_lower for the packed normalized basis.

theorem message_lower (n j : Nat) (a : Nat → E2) (hb : n ≤ 2^64)
    (hj : j < n) (ha : a j ≠ 0) : j ≤ (message n a).natDegree := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : a n = 0
    · have h : j < n := by
        have : j ≠ n := fun e => ha (e.symm ▸ hz)
        omega
      rw [message,Finset.sum_range_succ,hz,map_zero,zero_mul,add_zero]
      exact ih (by omega) h
    · by_cases hn : n = 0
      · omega
      have deg : (C (a n) * (novel n).map (algebraMap K E2)).natDegree = n := by
        rw [natDegree_C_mul hz,natDegree_map,natDegree_novel (by omega)]
      have lt := message_lt (show 0 < n by omega) (by omega) a
      rw [message,Finset.sum_range_succ,natDegree_add_eq_right_of_natDegree_lt
        (by rw [deg]; exact lt),deg]
      omega


theorem HighBytes.degree {l : Fin 3} {π : Proof} {p : Array FE2} (h : HighBytes l π p)
    (guard : highGuard π = true) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree := by
  let start := highCount l - 4
  have hb : highBlock π (highOffset l + 16*start) = true := by
    obtain ⟨⟨a,b⟩,c⟩ := (Bool.and_eq_true_iff.mp guard).imp_left Bool.and_eq_true_iff.mp
    unfold start
    fin_cases l
    · exact a
    · exact b
    · exact c
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp hb
  have hj := List.mem_range.mp hj
  have nz := of_decide_eq_true nz
  have bounds : 4 ≤ highCount l ∧ 4 < lowCount l + start ∧ supplied l ≤ 2^64 := by
    unfold start; fin_cases l <;> decide
  have lt : start+j < highCount l := by unfold start; omega
  rw [polynomial_eq]
  refine lt_of_lt_of_le (show 4 < lowCount l + (start+j) by omega)
    (message_lower _ _ _ bounds.2.2 (by unfold supplied; omega) ?_)
  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,← h.data _ lt]
  rw [show highOffset l + 16*(start+j) = highOffset l + 16*start + 16*j by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))

end Packed674.Machine

end ScopePackedHighDegree
