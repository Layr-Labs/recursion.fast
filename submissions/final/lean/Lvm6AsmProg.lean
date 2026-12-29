import Lvm6Stmt
import Lvm6FSGroup
import Lvm6KStmt
import Lvm6KProgS6
import Lvm6SpProg
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V
open LeanVM.Protocol.EndToEnd.Front (Doomed)
inductive Op
  | rd
  | smp
  | cap (ht w:ℕ)
  | opn (i:ℕ)
  deriving DecidableEq
def PO:V.Prims (List Op) where
  skip:=[]
  seq:=(· ++ ·)
  rd _:=[.rd]
  draw _ _:=[.smp]
  cap ht w:=[.cap ht w]
  reset:=[]
  opn i:=[.opn i]
def opsOf (L:List V.Lev) (s:List V.Item):List Op:=PO.walk L s
theorem opsOf_nil (L:List V.Lev):opsOf L []=[]:=rfl
theorem opsOf_append (L:List V.Lev) (s t:List V.Item) :
    opsOf L (s ++ t)=opsOf L s ++ opsOf L t:=by
  induction s with
  | nil => rfl
  | cons it s ih =>
    show PO.item L it ++ opsOf L (s ++ t)=(PO.item L it ++ opsOf L s) ++ opsOf L t
    rw [ih,List.append_assoc]
theorem po_rep (o:Op) : ∀ m,PO.rep [o] m=List.replicate m o
  | 0 => rfl
  | m + 1 => by
    show [o] ++ PO.rep [o] m=o :: List.replicate m o
    rw [po_rep o m]; rfl
theorem po_rep_draw (c:ℕ→Bool) (u:List ℕ→ℕ→List ℕ) (m:ℕ) :
    PO.rep (PO.draw c u) m=List.replicate m .smp:=po_rep .smp m
theorem po_rep_rd (w m:ℕ):PO.rep (PO.rd w) m=List.replicate m .rd:=po_rep .rd m
def Follows {α:Type}:VerifierProgram α→List Op→Prop
  | .ret _,os => os=[]
  | .fail,_ => True
  | .grind _ _,_ => False
  | .read k,os => os.head? = some .rd ∧ ∀ x,Follows (k x) os.tail
  | .sample k,os => os.head? = some .smp ∧ ∀ c,Follows (k c) os.tail
  | .commit ht w k,os => os.head? = some (.cap ht w)∧Follows k os.tail
  | .query i _ k,os => os.head? = some (.opn i) ∧ ∀ r,Follows (k r) os.tail
section Follows
variable {α β:Type}
theorem Follows.bind {p:VerifierProgram α} {f:α→VerifierProgram β} {o₁ o₂:List Op}
    (hp:Follows p o₁) (hf : ∀ a,Follows (f a) o₂):Follows (p.bind f) (o₁ ++ o₂):=by
  induction p generalizing o₁ with
  | ret a =>
    have h:o₁=[]:=hp
    subst h; exact hf a
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1,h2⟩:=hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1,fun r ↦ ih r (h2 r)⟩
theorem Follows.bind' {p:VerifierProgram α} {f:α→VerifierProgram β} {o₁ o₂:List Op}
    (hp:Follows p o₁) (hf : ∀ a,Follows (f a) o₂):Follows (p >>= f) (o₁ ++ o₂) :=
  Follows.bind hp hf
theorem Follows.noGrind : ∀ {p:VerifierProgram α} {os:List Op},Follows p os→p.NoGrind
  | .ret _,_,_ => trivial
  | .fail,_,_ => trivial
  | .grind _ _,_,h => h.elim
  | .read _,_,h => fun x ↦ (h.2 x).noGrind
  | .sample _,_,h => fun c ↦ (h.2 c).noGrind
  | .commit _ _ _,_,h => h.2.noGrind
  | .query _ _ _,_,h => fun r ↦ (h.2 r).noGrind
theorem follows_require (c:Prop) [Decidable c]:Follows (VerifierProgram.require c) []:=by
  unfold VerifierProgram.require; split <;> trivial
theorem follows_drawN {f:List E→VerifierProgram α} {o:List Op}
    (hf : ∀ cs,Follows (f cs) o) : ∀ n,Follows (drawN n f) (List.replicate n .smp ++ o)
  | 0 => hf []
  | n + 1 => ⟨rfl,fun c ↦ follows_drawN (f:=fun cs ↦ f (c :: cs)) (fun cs ↦ hf _) n⟩
theorem follows_grp6 (g k:ℕ) :
    Follows (grp6 g k) (.rd :: List.replicate (k + 1) .smp):=by
  refine ⟨rfl,fun _ ↦ ⟨rfl,fun c ↦ ?_⟩⟩
  show Follows (if powOK g c then _ else _) _
  split
  · simpa using follows_drawN (f:=fun cs ↦ VerifierProgram.ret (e2OfE c :: cs.map e2OfE))
      (o:=[]) (fun _ ↦ rfl) k
  · trivial
end Follows
structure Phases where
  commit:Shape→VerifierProgram StackClaim6
  tree:Shape→Hdr→VerifierProgram TreeOut
  sponge:Shape→Hdr→VerifierProgram TreeOut
  typed:Shape→Hdr→VerifierProgram (List StackClaim6)
  ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6
  whir:Shape→StackClaim6→VerifierProgram Bool
variable (Φ:Phases)
def batchJ (sh:Shape) (sl:List SliceClaim) (st:List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (sl.length + st.length≤sh.J₀) >>= fun _ ↦ Φ.ring sh sl st
def stackedOf (c0:StackClaim6) (t s:TreeOut) (ty:List StackClaim6):List StackClaim6 :=
  c0 :: (t.claims ++ (s.claims ++ ty))
def rest6 (sh:Shape) (x:Hdr) (c0:StackClaim6):VerifierProgram Bool :=
  Φ.tree sh x >>= fun t ↦ Φ.sponge sh x >>= fun s ↦ Φ.typed sh x >>= fun ty ↦
    batchJ Φ sh [t.slices,s.slices] (stackedOf c0 t s ty) >>= fun cl ↦ Φ.whir sh cl
def prog6 (sh:Shape) (_vk:Digest) (x:List UInt8):VerifierProgram Bool :=
  Φ.commit sh >>= fun c0 ↦ rest6 Φ sh (hdrView sh x) c0
structure PhasesFollow (sh:Shape):Prop where
  commit:Follows (Φ.commit sh) (opsOf sh.levs sh.commitPart)
  tree : ∀ x,Follows (Φ.tree sh x) (opsOf sh.levs sh.treePart)
  sponge : ∀ x,Follows (Φ.sponge sh x) (opsOf sh.levs sh.spongePart)
  typed : ∀ x,Follows (Φ.typed sh x) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus))
  ring : ∀ sl st,Follows (Φ.ring sh sl st) (opsOf sh.levs sh.ringPart)
  whir : ∀ cl,Follows (Φ.whir sh cl) (opsOf sh.levs sh.openPart)
theorem sched6_split (sh:Shape):opsOf sh.levs (sched6 sh) =
    opsOf sh.levs sh.commitPart ++ (opsOf sh.levs sh.treePart ++ (opsOf sh.levs sh.spongePart ++
      (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus) ++ (opsOf sh.levs sh.ringPart ++
        opsOf sh.levs sh.openPart)))):=by
  simp only [sched6,opsOf_append,List.append_assoc]
theorem prog6_sched {sh:Shape} (h:PhasesFollow Φ sh) (vk:Digest) (x:List UInt8) :
    Follows (prog6 Φ sh vk x) (opsOf sh.levs (sched6 sh)):=by
  rw [sched6_split]
  refine Follows.bind' h.commit fun c0 ↦ Follows.bind' (h.tree _) fun t ↦
    Follows.bind' (h.sponge _) fun s ↦ Follows.bind' (h.typed _) fun ty ↦
      Follows.bind' (Follows.bind' (o₁:=[]) (o₂:=opsOf sh.levs sh.ringPart)
        (follows_require _) fun _ ↦ h.ring _ _) fun cl ↦ h.whir cl
theorem prog6_noGrind {sh:Shape} (h:PhasesFollow Φ sh) (vk:Digest) (x:List UInt8) :
    (prog6 Φ sh vk x).NoGrind :=
  (prog6_sched Φ h vk x).noGrind
def commit6 (sh:Shape):VerifierProgram StackClaim6 :=
  VerifierProgram.readCommitment (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd >>=
    fun _ ↦ e2Sep >>= fun _ ↦ grp6 (sh.lvl 0).gOod (sh.M - 1) >>= fun z ↦
      e2Read >>= fun y ↦ pure (fun pt ↦ eqPt z pt,y)
theorem commit6_follows (sh:Shape):Follows (commit6 sh) (opsOf sh.levs sh.commitPart):=by
  have hops:opsOf sh.levs sh.commitPart=[.cap (sh.levs.getD 0 default).ht
      (sh.levs.getD 0 default).wd] ++ ([.smp] ++ ((.rd :: List.replicate (sh.M - 1 + 1) .smp) ++
        ([.rd] ++ []))):=by
    simp only [opsOf,Shape.commitPart,V.Prims.walk,V.Prims.item,po_rep_draw,po_rep_rd]
    simp [PO,List.replicate_succ]
  rw [hops]
  exact Follows.bind' ⟨rfl,rfl⟩ fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (follows_grp6 _ _) fun _ ↦ Follows.bind' ⟨rfl,fun _ ↦ rfl⟩ fun _ ↦ rfl
def phases6 (typed:Shape→Hdr→VerifierProgram (List StackClaim6))
    (ring:Shape→List SliceClaim→List StackClaim6→VerifierProgram StackClaim6)
    (whir:Shape→StackClaim6→VerifierProgram Bool):Phases :=
  ⟨commit6,K.treeProgS6,SP.spongePhase6,typed,ring,whir⟩
end Lvm6
