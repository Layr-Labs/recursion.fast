import PrivateTests
import PrivateFrontData
import ColumnCoverage

-- Adapted from SharedEvents. All grid and opening tests use the same fixed key.
namespace Packed674.Columns14.JointDomain.Replay
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Lvm6.V Finset
open Machine.Chain (drawPast challengesAt)

open Machine.Chain (absorbed)
open SharedChain (FrontData)
open Transcript (firstLoss firstPrice)
open SharedChain (highAt rootAt)
def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (JointDomain.blockAt k + 17)) (samplesAt t (JointDomain.seedAt k)).toList
attribute [local irreducible] JointDomain.keys JointDomain.coordinates JointDomain.maskLimit
def dataAt (pre t : Log) (k : Fin 3) := JointDomain.Seed.seedData k pre (rootAt t k)
variable {k : Fin 3}
def morePos (l : Layer) : {n : Nat} → Draw n → List Nat → List Nat
  | 0,_,ps => ps.take (Trial.queries l)
  | _+1,x,ps => morePos l (Fin.tail x) (ps ++ Trial.positions l ⟨(x 0).toArray⟩ 6)

def drawPos (l : Layer) (x : Draw (Trial.extra l+1)) :=
  let b := digestBytes (x 0)
  morePos l (Fin.tail x) (Trial.positions l (b.extract 0 16 ++ b.extract 24 32) 4)

def positionsAt (t : Log) (p : Nat) (l : Layer) := drawPos l (drawsAt t p (Trial.extra l+1))
def rowInputs (x : JointDomain.Position k → Word) (cs : Array (FE2 × FE2)) :
    List Nat → ByteArray → Array Packed674.Sample → Array Packed674.Sample
  | [],_,rs => rs
  | p::rest,v,rs =>
      let point := if hp : p < JointDomain.domainSize k then (x ⟨p,hp⟩).toNat else 0
      rowInputs x cs rest (v.extract 256 (256+rest.length*256)) (collect (tree k) cs point (v.extract 0 256) rs)

def rowsAt (k : Fin 3) (x : JointDomain.Position k → Word) (q : ByteArray) (t : Log) :=
  rowInputs x (challengesAt t (JointDomain.blockAt k)) (positionsAt t (JointDomain.drawAt k) (tree k)) (absorbed q) #[]

def mixInput (u : Assignment JointDomain.keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) (q : ByteArray) :
    MixInput :=
  let f := fourAt t k
  ⟨f.project (prior t).1,f.eval (prior t).2,
    f.d.out ++ (rowsAt k (JointDomain.coordinates u k) q t).toList,highFour (highAt t l)⟩

def step (a : MixInput) (k l : Fin 3) (r : E2) : Weight × E2 :=
  let n := Basis.bits l
  (transfer (lowRecode 4 n (97*2^(Input.shift k))) a.proj r a.samples,
    a.y + r * (batchPoly (Columns14.valueTerm (Input.shift k) a.high) a.samples).eval r)

def nextWeightAt (u : Assignment JointDomain.keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) :=
  step (mixInput u k l prior t (queryAt t (JointDomain.mixAt l))) k l (Packed674.Wire.fieldOf (Machine.Chain.digestAt t (JointDomain.mixAt l)))

def middleWeightAt (vk : Digest) (u : Assignment JointDomain.keys) := nextWeightAt u 0 1 (SharedChain.firstWeightAt vk)
def lastWeightAt (vk : Digest) (u : Assignment JointDomain.keys) := nextWeightAt u 1 2 (middleWeightAt vk u)
def messageAt (k : Fin 3) (x : JointDomain.Position k → Word) (pre t : Log) : Tup E2 4 :=
  JointDomain.Seed.select x (dataAt pre t k) (samplesAt t (JointDomain.seedAt k)).toList


abbrev Base (x : JointDomain.Position k → Word) := Log → ByteArray → Log → JointDomain.Seed.LayerState x 4
def seedFeed (x : JointDomain.Position k → Word) (p : Nat) (f : Base x) : JointDomain.Seed.Feed x 4 :=
  fun pre q t => (f pre q t,(samplesAt t p).toList)
def layerBase {u : Assignment JointDomain.keys} (i : Fin (JointDomain.maskLimit u)) (k : Fin 3)
    (input : Log → Weight × E2) : Base (JointDomain.coordinates u k) := fun pre _ t =>
  let x := JointDomain.coordinates u k
  let R := if hr : ¬ Repeats 16 x then JointDomain.Seed.chartAt u k i hr else ∅
  JointDomain.Seed.initialLayer k x (dataAt pre t k) (input t).1 (input t).2 (samplesAt t (JointDomain.seedAt k)).toList R

private theorem test_skip_ok : OrdinaryTest Test.skip := skip_ok

private theorem sampleTest_ok {α : Type} {P pre post : _} (S : _) (h : _) (n : Nat) :
    OrdinaryTest (BEEP.Grid.sampleTest (α := α) (P := P) (pre := pre) (post := post) S h n) := ⟨rfl,fun a => JointDomain.follow_away _ a⟩

attribute [local irreducible] Internal.checkedData Unified.Terminal.liveOk

private theorem grid_choose_ordinary (x : _) (stmt : Digest) (s : _) (h' : _) (n : Nat) :
    OrdinaryTest (BEEP.Grid.privateChoose x stmt s h' n) := by
  unfold BEEP.Grid.privateChoose
  split
  · split
    · split
      · exact sampleTest_ok _ _ _
      · exact test_skip_ok
    · exact test_skip_ok
  · exact test_skip_ok

private theorem grid_parse_ordinary' (test : _ → Nat → Test)
    (ht : ∀ h' n, OrdinaryTest (test h' n)) :
    ∀ (gs : List BEEP.Grid.Group) h k xs q, OrdinaryTest (BEEP.Grid.parse test gs h k xs q)
  | [], _, _, _, _ => test_skip_ok
  | (_, n) :: gs, h, k, xs, q => by
      unfold BEEP.Grid.parse
      dsimp only
      split
      · exact ht _ _
      · exact grid_parse_ordinary' test ht gs _ _ _ _
def firstMix (vk : Digest) (u : Assignment JointDomain.keys) : JointDomain.Ordinary := fun pre q t =>
  if h : ∃ cl, FrontData vk t 152 cl then
    let T := messageAt 0 (JointDomain.coordinates u 0) pre t
    ⟨Test.fields 4 (firstLoss T h.choose (q.extract 32 80)) (firstPrice _ _ _),⟨rfl,fun a => JointDomain.follow_away _ a⟩⟩
  else ⟨Test.skip,skip_ok⟩

def earlyPolyAt (k l : Fin 3) (x : JointDomain.Position l → Word) (pre t : Log) :=
  full (Input.shift k) (interleaved l (messageAt l x pre t)) (highFour (highAt t l))

def terminalAt (t : Log) :=
  let q := (t.head?.getD default).1
  Reader.rawTail (q.extract 32 (32+1616))

def polynomials (u : Assignment JointDomain.keys) : Fin 3 → Log → Log → E2[X] :=
  ![earlyPolyAt 0 1 (JointDomain.coordinates u 1),earlyPolyAt 1 2 (JointDomain.coordinates u 2),
    fun _ t => terminalPoly (terminalPad (terminalAt t) 101)]

theorem switch_ok (price : Nat) (bad : Finset (Fin 1 → E2)) :
    OrdinaryTest (priceSwitch price bad) := by
  unfold priceSwitch
  split
  · exact ⟨rfl,fun a => JointDomain.follow_away _ a⟩
  · exact skip_ok

def ordinarySwitch (price : Nat) (bad : Finset (Fin 1 → E2)) :
    {t : Test // t.excess = 0 ∧ ∀ a, JointDomain.Away (t.run a)} :=
  ⟨priceSwitch price bad,switch_ok price bad⟩

def laterMix (u : Assignment JointDomain.keys) (k l : Fin 3) (prior : Log → Weight × E2) : JointDomain.Ordinary :=
  fun pre q t =>
    let a := mixInput u k l prior t q
    let P := earlyPolyAt k l (JointDomain.coordinates u l) pre t
    let bad := switchEvent (a.proj P - a.y) P a.samples
    ordinarySwitch (9+Trial.queries (tree k)) bad

def grid (vk : Digest) (u : Assignment JointDomain.keys) : JointDomain.Ordinary := fun pre q t =>
  let T := messageAt 0 (JointDomain.coordinates u 0) pre ((q,default)::t)
  let test := BEEP.Grid.privateChoose (BEEP.Grid.privateHeader vk t) (BEEP.Grid.privateStatement vk t)
    (recover (extend (extract T)))
  ⟨BEEP.Grid.parse test BEEP.Grid.privateGroups [] 128 (t.reverse.drop 32) q,
    grid_parse_ordinary' _ (grid_choose_ordinary _ _ _) _ _ _ _ _⟩

def drawSites (u : Assignment JointDomain.keys) (k : Fin 3) (pre : Log) (_ : ByteArray) (t : Log) :=
  let past := drawPast k t
  let root := rootAt past k
  let cs := challengesAt past (JointDomain.blockAt k)
  (trial_sites k (frozenPrefix pre root) root (JointDomain.coordinates u k) cs (polynomials u k pre t)).image Fin.val ∪
    JointBinding.exceptions (tree k) pre

def route (vk : Digest) : JointDomain.Route where
  feed u i k := seedFeed (JointDomain.coordinates u k) (JointDomain.seedAt k)
    (layerBase i k (![(SharedChain.firstWeightAt vk),middleWeightAt vk u,lastWeightAt vk u] k))
  mix u _ := ![firstMix vk u,laterMix u 0 1 (SharedChain.firstWeightAt vk),laterMix u 1 2 (middleWeightAt vk u)]
  grid u _ := grid vk u
  sites := drawSites

end
end Packed674.Columns14.JointDomain.Replay

-- Prior queries and the pending message determine the test before each draw.
/-! ## Grid -/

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
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t more pre tail : Log} {q : ByteArray} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}

theorem buffer_read (len : t.length = 32) (size : w.pending.size = 96)
    (eq : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    seedBuffer ((q,default)::(more.reverse ++ t)) 2 = w.pending := by
  obtain ⟨b,hb⟩ := eq
  have hd : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [seedBuffer,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse,len]),List.length_reverse,len]
  have first : (((more ++ [(q,default)])[0]?).getD default).1 = (more.headD (q,default)).1 := by
    cases more <;> rfl
  change (((more ++ [(q,default)])[0]?).getD default).1.extract 32 128 = _
  rw [first,hb,ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (w.pending ++ b).extract 0 96 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]


theorem selected_read (clean : ¬FullBad L) (seed : BEEP.TrialProof.Seeded L 0 initial c w)
    (before : At L v 32 w.st) (entry : TrialRoot (tree 0) L initial.1 j)
    (tr : Trail L v t 32 w.st) (eq : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (msg : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    JointDomain.Replay.messageAt 0 (JointDomain.coordinates u 0) pre ((q,default)::(more.reverse ++ t)) =
      JointDomain.Seed.select (JointDomain.coordinates u 0) (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1) initial.2.toList := by
  obtain ⟨r,hist₀⟩ := earlier hist tr.len
  have data := tr.dataAt clean (by decide) seed before eq hist₀ entry rfl
  have len := (BEEP.TrialProof.seed_run seed.source.1 seed.source.2).2.2.2
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := BEEP.TrialProof.seed_capture seed.source.1 seed.source.2
  have ds₀ := tr.drawsAt clean fin before (by decide)
  have ss : samplesAt ((q,default)::(more.reverse ++ t)) 2 = initial.2 := by
    have ds := draws_read (more := (q,default)::more.reverse) tr.len
    change drawsAt ((q,default)::(more.reverse ++ t)) 2 30 = _ at ds
    rw [samplesAt,buffer_read tr.len len msg,ds,ds₀,samples]
  rw [JointDomain.Replay.messageAt,show JointDomain.seedAt 0 = 2 from rfl,ss]
  have same : JointDomain.Replay.dataAt pre (((q,default)::more.reverse) ++ t) 0 =
      JointDomain.Replay.dataAt pre t 0 := by
    unfold JointDomain.Replay.dataAt SharedChain.rootAt queryAt
    rw [lookup tr.len _ (by decide)]
  change JointDomain.Replay.dataAt pre ((q,default)::(more.reverse ++ t)) 0 = JointDomain.Replay.dataAt pre t 0 at same
  rw [same]
  exact congrArg (fun y => JointDomain.Seed.select (JointDomain.coordinates u 0) y initial.2.toList) data

theorem grid_issue (vk : Digest) (a : Assignment JointDomain.keys) (i : Fin (JointDomain.maskLimit a)) (lo : 32 ≤ t.length) (hi : t.length < 152) :
    JointDomain.issue (JointDomain.Replay.route vk).events a i pre q t = (JointDomain.Replay.grid vk a pre q t).val := by
  have free : ¬ ∃ x : Charge, JointDomain.slot x = t.length := by
    rintro ⟨x,h⟩
    have bound : ∀ x : Charge, JointDomain.slot x < 32 ∨ 152 ≤ JointDomain.slot x := by
      intro b
      cases b <;> decide +revert
    have := bound x
    omega
  have notDraw : ¬ ∃ k, JointDomain.drawAt k = t.length := by
    rintro ⟨k,h⟩
    exact free ⟨.draw k,h⟩
  rw [JointDomain.issue,dite_eq_right notDraw]
  simp only [JointDomain.Route.events,dite_eq_right free]
  rfl

attribute [local irreducible] Internal.checkedData Unified.Terminal.liveOk privateGroups parse BEEP.Grid.privateHeader BEEP.Grid.privateStatement JointDomain.Replay.messageAt JointDomain.Seed.select recover extend extract
theorem grid_start {vk stmt : Digest} (key : Internal.matchesHeader vk stmt front = true)
    (clean : ¬FullBad L) (seed : BEEP.TrialProof.Seeded L 0 initial c w)
    (view : View π front v) (before : At L v 32 w.st) (entry : TrialRoot (tree 0) L initial.1 j)
    (tr : Trail L v t 32 w.st) (i : Fin (JointDomain.maskLimit u))
    {s : Stack} (hs : s = recover (extend (extract (JointDomain.Seed.select (JointDomain.coordinates u 0)
      (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1) initial.2.toList))))
    (low : IsLowB s) (st : Packed674.Unified.Terminal.liveOk = true)
    (check : Internal.checkedData.1 = true) :
    Fixed (JointDomain.issue (JointDomain.Replay.route vk).events u i) (sampleTest (Packed674.Shared.PrivateGrid.frontSpec st check (Internal.headerView front) stmt s low)) L t privateGroups [] (privateStart w) := by
  intro more y prefixLog suffix eq hist msg lt
  rw [BEEP.Grid.privateDraws] at lt
  have len := (BEEP.TrialProof.seed_run seed.source.1 seed.source.2).2.2.2
  have hdrop : (more.reverse ++ t).reverse.drop 32 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show t.reverse.length = 32 from (List.length_reverse.trans tr.len)) ▸ List.drop_left
  rw [grid_issue vk _ _ (by rw [List.length_append,List.length_reverse,tr.len]; omega)
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)]
  change parse (BEEP.Grid.privateChoose _ _ _) privateGroups [] 128 _ _ = _
  obtain ⟨headerEq,stmtEq⟩ := header_read (more := more.reverse) view tr key
  rw [hdrop,headerEq,stmtEq,
    selected_read (u := u) clean seed before entry tr eq hist msg,← hs,
    BEEP.Grid.privateChoose,dite_eq_left st,dite_eq_left check,dite_eq_left low,
    show (privateStart w).buf.size = 96 from len]

end
end Packed674.Columns14.SharedChain
end
