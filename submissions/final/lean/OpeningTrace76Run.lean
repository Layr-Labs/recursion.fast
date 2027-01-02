import OpeningTrace76
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
attribute [local irreducible] trialFolds trialRows trialSeed trialDraw trialOpenRows Columns14.Recover9.fill9
def Early (L : Log) (l : Layer) (s : PartialOpening) (c : Cursor)
    (z : PartialOpening) (t : Cursor) (cs : Pairs) : Prop :=
  ∃ ss y u high v next w d e bytes rows a r,
    Four L l c u s.next.2 s.target cs ss y ∧
    Success L (takeBytes 64) u high v ∧ highBlock high 0 = true ∧
    Success L (trialSeed (if l == .first then .middle else .last)) v next w ∧
    Success L advance w d e ∧
    Success L (trialRows l s.next.1 cs #[]) e (bytes,rows) a ∧
    Success L (group (9+queries l)) a r t ∧ z = advanceClaim l s cs ss y high next rows r
theorem early {l : Layer} {s z : PartialOpening}
    (h : Success L (trialEarly l s) c z t) : ∃ cs, Early L l s c z t cs := by
  unfold trialEarly at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  obtain ⟨_,vg,test,h⟩ := success_bind h
  obtain ⟨nonzero,hvg⟩ := guard_ok test
  subst vg
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨d,e,adv,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,wr,grouped,h⟩ := success_bind h
  obtain ⟨out,ht⟩ := pure_ok h
  subst t
  exact ⟨cs,ss,y,u,high,v,next,w,d,e,bytes,rows,a,r,four fold,read,nonzero,seeded,adv,auth,grouped,out⟩
def restored (raw : ByteArray) (r : Array FE2) :=
  raw.extract 0 1024 ++ (List.range 9).foldl (fun b i => b ++ bytesE r[64+i]!) ByteArray.empty ++
    raw.extract 1168 1616
def Last (L : Log) (lambda : FE2) (s : PartialOpening) (c : Cursor)
    (v : Pending) (t : Cursor) : Prop :=
  ∃ y u raw r,
    Four L .last c u s.next.2 s.target v.cs v.samples y ∧
    (u.k = Transport.tagAt - 1024 ∧ u.pending.isEmpty = true ∧ v.samples.size = 9) ∧
    Success L (takeBytes 1616 false) u raw t ∧
    Columns14.Recover9.fill9 v.samples (Array.ofFn fun i : Fin 101 => readE raw (16*i.val)) = some r ∧
    r.size = 101 ∧ v.high = restored raw r ∧ v.root = s.next.1 ∧
    v.eq = equation s lambda v.cs y (tailPoly v.high)
theorem last {lambda : FE2} {s : PartialOpening} {v : Pending}
    (h : Success L (trialLast lambda s) c v t) : Last L lambda s c v t := by
  unfold trialLast at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨cur,w,got,h⟩ := success_bind h
  obtain ⟨hc,hw⟩ := cursor_ok got
  subst cur w
  obtain ⟨_,ug,test,h⟩ := success_bind h
  obtain ⟨ok,hug⟩ := guard_ok test
  subst ug
  obtain ⟨raw,q,read,h⟩ := success_bind h
  dsimp only at h
  split at h
  · rename_i r fill
    obtain ⟨_,vg,test,h⟩ := success_bind h
    obtain ⟨size,hvg⟩ := guard_ok test
    subst vg
    obtain ⟨hv,ht⟩ := pure_ok h
    subst v t
    exact ⟨y,u,raw,r,four fold,ok,read,fill,size,rfl,rfl,rfl⟩
  · cases h
def Run (L : Log) (target : FE2) (initial : Digest × Array Sample)
    (c : Cursor) (v : Pending) (t : Cursor) (a b : Pairs) : Prop :=
  ∃ answers u w s x z y,
    Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
    Early L .first (start initial target answers v.eq.lambda) w s x a ∧
    Early L .middle s x z y b ∧ Last L v.eq.lambda z y v t
theorem run {target : FE2} {initial : Digest × Array Sample} {v : Pending}
    (h : Success L (prepare target initial) c v t) : ∃ a b, Run L target initial c v t a b := by
  unfold prepare at h
  obtain ⟨answers,u,read,h⟩ := success_bind h
  obtain ⟨lambda,w,grouped,h⟩ := success_bind h
  obtain ⟨s,x,first,h⟩ := success_bind h
  obtain ⟨z,y,middle,h⟩ := success_bind h
  obtain ⟨a,ha⟩ := early first
  obtain ⟨b,hb⟩ := early middle
  have hc := last h
  have hl : v.eq.lambda = lambda := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he⟩ := hc
    rw [he]; rfl
  subst lambda
  exact ⟨a,b,answers,u,w,s,x,z,y,read,grouped,ha,hb,hc⟩
def alphas (cs : Pairs) := (cs.map Prod.fst).toList
def low (v : Pending) := Columns14.terminalPad (tailPoly v.high) 97
theorem Four.size {l : Layer} {samples ss : Array Sample} {target y : FE2} {cs : Pairs}
    (h : Four L l c t samples target cs ss y) : (alphas cs).length = 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,size,_⟩ := h
  simpa [alphas] using size
theorem Early.split {l : Layer} {s z : PartialOpening} {cs : Pairs} (h : Early L l s c z t cs) :
    (alphas cs).length = 4 ∧ z.alphas.toList = s.alphas.toList ++ alphas cs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fold,_,_,_,_,_,_,he⟩ := h
  exact ⟨fold.size,by rw [he]; simp only [advanceClaim,Array.toList_append,alphas]⟩
theorem Run.split {target : FE2} {initial : Digest × Array Sample} {v : Pending} {a b : Pairs}
    (h : Run L target initial c v t a b) :
    (alphas a).length = 4 ∧ (alphas b).length = 4 ∧ (alphas v.cs).length = 4 ∧
    v.eq.alphas.toList = alphas a ++ alphas b ++ alphas v.cs ∧
    v.eq.poly = (low v).extract 0 128 ∧ (low v).size = 132 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,first,middle,last⟩ := h
  obtain ⟨ha,e₁⟩ := first.split
  obtain ⟨hb,e₂⟩ := middle.split
  obtain ⟨_,_,_,_,fold,_,_,_,_,_,_,eq⟩ := last
  refine ⟨ha,hb,fold.size,?_,?_,?_⟩
  · rw [eq]
    simp only [equation,Array.toList_append,e₂,e₁,start,Array.toList_empty,List.nil_append,alphas]
  · simpa only [equation,low] using congrArg Equation.poly eq
  · simp [low,Columns14.terminalPad]
end Trial.Entry.Opening.Trace
