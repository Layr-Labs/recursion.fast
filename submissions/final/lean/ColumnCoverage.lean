import ColumnLater
import ColumnQuota

/-! ## Dispatch -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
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
private theorem test_skip_excess : Test.skip.excess = 0 := rfl

private theorem sampleTest_excess {α : Type} {P pre post : _} (S : _) (h : _) (n : Nat) :
    (BEEP.Grid.sampleTest (α := α) (P := P) (pre := pre) (post := post) S h n).excess = 0 := rfl

private theorem grid_choose_excess_zero (x : _) (s : _) (h' : _) (n : Nat) :
    (BEEP.Grid.choose x s h' n).excess = 0 := by
  unfold BEEP.Grid.choose
  split
  · split
    · exact sampleTest_excess _ _ _
    · exact test_skip_excess
  · exact test_skip_excess

private theorem grid_parse_excess_zero' (test : _ → Nat → Test)
    (ht : ∀ h' n, (test h' n).excess = 0) :
    ∀ (gs : List BEEP.Grid.Group) h k xs q, (BEEP.Grid.parse test gs h k xs q).excess = 0
  | [], _, _, _, _ => test_skip_excess
  | (_, n) :: gs, h, k, xs, q => by
      unfold BEEP.Grid.parse
      dsimp only
      split
      · exact ht _ _
      · exact grid_parse_excess_zero' test ht gs _ _ _ _
def firstLoss (T : Tup E2 4) (cl : FClaim) (v : ByteArray) : Finset (Fin 1 → E2) :=
  if cl.dec.Holds 21 (recover (extend (extract T))) then ∅ else
    (univ.filter fun r : E2 => firstBatch cl.v.toE2 v r = initialWeight cl r T).image (fun r _ => r)

theorem firstPrice (T : Tup E2 4) (cl : FClaim) (v : ByteArray) :
    (firstLoss T cl v).card * 2^128 ≤ 4 * (2^128)^1 := by
  unfold firstLoss
  split
  · simp
  next bad =>
    exact (Nat.mul_le_mul_right _ (card_image_le.trans (recovery_bound cl T v bad))).trans (by decide)

def firstMix (u : Assignment keys) : Policy.Ordinary := fun pre q t =>
  if h : ∃ cl, FrontData t 203 cl then
    let T := messageAt 0 (coordinates u 0) pre t
    ⟨Test.fields 4 (firstLoss T h.choose (q.extract 32 80)) (firstPrice _ _ _),rfl⟩
  else ⟨Test.skip,rfl⟩

def earlyPolyAt (k l : Fin 3) (x : Position l → Word) (pre t : Log) :=
  full (Input.shift k) (interleaved l (messageAt l x pre t)) (highFour (highAt t l))

def terminalAt (t : Log) :=
  let q := (t.head?.getD default).1
  Reader.rawTail (q.extract 32 (32+1616))

def polynomials (u : Assignment keys) : Fin 3 → Log → Log → E2[X] :=
  ![earlyPolyAt 0 1 (coordinates u 1),earlyPolyAt 1 2 (coordinates u 2),
    fun _ t => terminalPoly (terminalPad (terminalAt t) 101)]

def laterMix (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) : Policy.Ordinary :=
  fun pre q t =>
    let a := mixInput u k l prior t q
    let P := earlyPolyAt k l (coordinates u l) pre t
    let bad := switchEvent (a.proj P - a.y) P a.samples
    ⟨priceSwitch (9+Reader.draws (tree k)) bad,by unfold priceSwitch; split <;> rfl⟩

def grid (u : Assignment keys) : Policy.Ordinary := fun pre q t =>
  let T := messageAt 0 (coordinates u 0) pre ((q,default)::t)
  let test := BEEP.Grid.choose (BEEP.Grid.header t) (recover (extend (extract T)))
  ⟨BEEP.Grid.parse test BEEP.Grid.groups [] 128 (t.reverse.drop 32) q,
    grid_parse_excess_zero' _ (grid_choose_excess_zero _ _) _ _ _ _ _⟩

def drawSites (u : Assignment keys) (k : Fin 3) (pre : Log) (_ : ByteArray) (t : Log) :=
  let past := drawPast k t
  let root := rootAt past k
  let cs := challengesAt past (Policy.blockAt k)
  (sites k (frozenPrefix pre root) root (coordinates u k) cs (polynomials u k pre t)).image Fin.val ∪
    Binding.extra k pre root

def route : Policy.Route where
  feed u i k := seedFeed (coordinates u k) (Policy.seedAt k)
    (layerBase i k (![firstWeightAt,middleWeightAt u,lastWeightAt u] k))
  mix u _ := ![firstMix u,laterMix u 0 1 firstWeightAt,laterMix u 1 2 (middleWeightAt u)]
  grid u _ := grid u
  sites := drawSites
end
end Packed674.Columns14.Transcript

end

/-! ## DrawHistory -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine.Chain (drawPast nonce_cap history_tail drawPrefix drawPrefix_eq)
def drawSpan (k : Fin 3) : Nat := if k = 2 then 325 else Policy.drawAt k
structure DrawHistory (L : Log) (v : Proof) (k : Fin 3) (req : Request) (t : Log) : Prop where
  hist : History L req.query t
  len : t.length = Policy.drawAt k
  past : ∃ s, Trail L v (drawPast k t) (drawSpan k) s
  prev : ∀ pre, History pre req.query t → ∃ q, History pre q (drawPast k t)

variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment keys}
    {initial : Digest × Array Packed674.Sample} {c w : Packed674.Wire.Cursor} {j : Fin L.length}
theorem draw_late (k : Fin 3) : Policy.seedAt k + 30 ≤ drawSpan k ∧ Policy.blockAt k + 17 ≤ drawSpan k := by
  fin_cases k <;> decide
variable {L t : Log} {v π front : Proof} {k : Fin 3} {req : Request}

theorem early_draw_history (ne : k ≠ 2) (a : At L v (Policy.drawAt k) req.state)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) : ∃ t, DrawHistory L v k req t := by
  obtain ⟨t,h,tr⟩ := a.trail_for (by fin_cases k <;> decide) ver req.nonce (nonce_cap req)
  refine ⟨t,h,tr.len,⟨req.state,?_⟩,?_⟩
  · rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne]; exact tr
  · intro pre prev
    rw [drawPast,ite_eq_right ne]
    exact ⟨_,prev⟩
theorem final_draw_history {st : Reader.PartialOpening} {z : Packed674.Wire.State} {b : BEEP.Block} {c w i j : Cursor} {r : FE2} {eqn : Equation}
    (h : View π front v) (run : Reader.LastAt L st i j c w r eqn b req z)
    (a : CursorAt L v π 308 14968 0 c)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, DrawHistory L v 2 req t ∧ terminalAt t = z.2.2.2.2.2 := by
  obtain ⟨u,ss,high,fold,read,poly,_⟩ := run.fold
  obtain ⟨_,endFold⟩ := folds_trace h fold.run (by decide) (by decide) schedule_fit.last a
  obtain ⟨_,_,len,eq⟩ := Packed674.Wire.take_ok read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  have pen : req.cursor.pending = high := by
    rw [eq]; exact (congrArg (· ++ high) empty).trans ByteArray.empty_append
  obtain ⟨rows,au⟩ := run.auth
  have atEnd : At L v 325 req.cursor.st := by rw [eq]; exact endFold.state
  have size : (digestBytes req.cursor.st).size = 32 := req.cursor.st.size_toArray
  have cap : (digestBytes req.cursor.st ++ req.cursor.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,size,pen,len]; decide
  obtain ⟨t,hist,tr⟩ := atEnd.trail_for (by decide) ver _ cap
  let pair := (digestBytes req.cursor.st ++ req.cursor.pending,req.state)
  have he : History L req.query (pair::t) := .next hist au.mem (nonce_cap req)
  refine ⟨pair::t,⟨he,?_,⟨req.cursor.st,tr⟩,?_⟩,?_⟩
  · rw [List.length_cons,tr.len]; rfl
  · intro pre prev
    exact history_tail prev (history_nonempty hist)
  · simp only [terminalAt,pair,List.head?_cons,Option.getD_some,pen,poly,
      ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    have slice : high.extract 0 1616 = high := by rw [← len,ByteArray.extract_zero_size]
    exact congrArg (fun x => Array.ofFn fun i : Fin 101 => readE x (16*i.val)) slice

end
end Packed674.Columns14.Transcript

end

/-! ## Binding -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Multiproof.TruncatedMerkle Binding Finset
open Machine.Chain (drawPast drawPrefix drawPrefix_eq Extras)
open scoped NNReal
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}
theorem frozen_draw (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (Policy.seedAt k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (eq : L = pre ++ tail) (hist : History pre req.query t) :
    rootAt (drawPast k t) k = initial.1 ∧ frozenPrefix pre initial.1 = L.take (j.val+1) := by
  obtain ⟨s,tr⟩ := dh.past
  obtain ⟨z,hz⟩ := dh.prev pre hist
  have hr := tr.rootAt clean (draw_late k).1 seed atSeed eq hz
  have hf := tr.frozen clean (draw_late k).1 seed atSeed eq hz entry
  rw [hr] at hf
  exact ⟨hr,hf⟩

theorem admit_late (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (Policy.seedAt k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) (pay : Packed674.Late.paid (tree k) d)
    (pos : 0 < i) (hi : i < 2*(tree k).count)
    (node : (tree k).NodeRequest i q) (mem : (q,a) ∈ L) (absent : (q,a) ∉ drawPrefix L req)
    (short : (tree k).width i < 31)
    (key : canonical (tree k) (L.take (j.val+1)) initial.1 i =
      some (trimMchg ((tree k).width i) a)) : retro L := by
  obtain ⟨pre,tail,eq,early,hist⟩ := later clean dh.hist draw mem (request_ne _ _ node) absent
  refine retro_of_charge eq (List.ne_nil_of_mem early) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ok : ¬FullBad pre := not_fullBad_of_append (eq ▸ clean)
  have ss : ¬Packed674.Late.Bad pre := fun bad => safe (eq.symm ▸ Packed674.Late.bad_mono bad)
  have size : pre.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  obtain ⟨hr,hf⟩ := frozen_draw clean dh seed atSeed entry eq hist
  apply Packed674.Late.mem_pool ok ss size hist early pay
  have root : Packed674.Late.chargedRoot k t = rootAt (drawPast k t) k := by
    unfold Packed674.Late.chargedRoot
    rw [dh.len]
    fin_cases k <;> rfl
  dsimp only
  rwa [root,hr,hf]

theorem paid14 {ps : List Nat} {last : Digest}
    (draw : (Reader.draw (tree k) req.state req.nonce).runLog L = some (some (ps,last))) :
    ∃ d, (req.query,d) ∈ L ∧ Packed674.Late.paid (tree k) d := by
  fin_cases k
  · change (Reader.draw .first _ _).runLog _ = _ at draw
    simp only [Reader.draw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at draw
    split at draw
    · obtain ⟨d,mem,h⟩ := Layer.query_inv draw
      split at h
      next pay => exact ⟨d,mem,pay⟩
      next => cases h
    · cases draw
  · exact paid_draw (k := 1) draw
  · exact paid_draw (k := 2) draw

structure Bound (L : Log) (k : Fin 3) (root : Digest) (req : Request) (pre : Log)
    (extraSet : Extras) : Prop where
  small : (extraSet k (drawPrefix L req) root).card ≤ Binding.truncHitWeight (tree k).idx (drawPrefix L req)
  paths : ∀ {last : Digest} {ps : List Nat},
    Packed674.Wire.Anchored L req.state →
    (Reader.draw (tree k) req.state req.nonce).runLog L = some (some (ps,last)) →
    ps.length = Reader.draws (tree k) → ∀ j : Position k, j.val ∈ ps → j.val ∉ extraSet k (drawPrefix L req) root →
    ∀ row, (tree k).Opened root L j.val row →
    (tree k).Opened root pre j.val row ∧ (tree k).Unambiguous pre root j.val
theorem prefix_cut (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (Policy.seedAt k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) :
    j.val+1 ≤ (drawPrefix L req).length := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem draw
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e]
  have hist := dh.hist.prefix clean e
  rw [List.append_assoc] at e
  obtain ⟨_,eq⟩ := frozen_draw clean dh seed atSeed entry e hist
  have h := congrArg List.length eq
  rw [frozenPrefix,List.length_take,List.length_take] at h
  omega

theorem bind_tree (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (Policy.seedAt k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (top : ¬ragBadTop28 L) (no : ¬retro L) :
    Bound L k initial.1 req (L.take (j.val+1)) Binding.extra := by
  have sub : List.IsPrefix (drawPrefix L req) L := List.takeWhile_prefix _
  constructor
  · apply exceptions_le_truncHitWeight
    obtain ⟨ys,he⟩ := sub
    exact ragNot_badTop28_of_append (he.symm ▸ top)
  · intro last ps _ run _ p _ miss row op
    obtain ⟨d,draw,pay⟩ := paid14 run
    have le := prefix_cut clean dh seed atSeed entry draw
    have hp : p.val < (tree k).count := op.1
    refine ⟨op.freeze entry.early ?_,unique_cut le sub clean hp miss initial.1⟩
    intro s i eq pos late
    obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top hp miss eq pos late
    have hi : i < 2*(tree k).count := by
      rw [← eq]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) ((tree k).leaf_range p.val hp).2
    exact no (admit_late clean safe cap dh seed atSeed entry draw pay pos hi node mem absent short key)
end
end Packed674.Columns14.Transcript

end

/-! ## Coverage -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
open Machine.Chain (drawPast drawPrefix drawPrefix_eq)

/-- The scored Merkle index must decode the compact 224-byte leaf. -/
def LeafReader : Prop :=
  ∀ {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {ps : List Nat} {rows out : Array Packed674.Sample} {c : Cursor},
    Reader.Evidence14 root L cs ps c rows out → ∀ poly : Array FE2,
      Packed674.Wire.Evidence .first root L cs poly ps c rows out

theorem leafReader_of_width (width : Layer.first.payloadSize = 224) : LeafReader := by
  intro root L cs ps rows out c ev poly
  induction ev with
  | done => exact .done
  | @step p ps c rows out x row c' point raw opened _ ih =>
    have hv : Layer.first.ValidRow row := by
      rw [Layer.ValidRow,Layer.expandPayload,Layer.payload,width]
      exact Reader.row14_valid raw
    have op : Layer.first.Opened root L p row := by
      rw [Layer.Opened,Layer.payload,width]
      exact ⟨opened.1,hv,opened.2.2⟩
    refine .step point ?_ op ih
    simp [Reader.row14,guard] at raw
    split at raw <;> simp_all
    split at raw <;> simp_all
    obtain ⟨rfl,rfl⟩ := raw
    simp_all [Packed674.Wire.readRow,guard]

variable {L t : Log} {v : Proof} {k : Fin 3} {req : Request} {u : Assignment keys}
    {initial : Digest × Array Packed674.Sample} {c w : Cursor} {j : Fin L.length}

attribute [local irreducible] Table.complete coordinates drawSites
theorem DrawHistory.coverage (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (sel : Selected route.events L u)
    (seed : Seeded L k initial c w) (a : At L v (Policy.seedAt k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {cs : Array (FE2 × FE2)} (cap : Captured L v (Policy.blockAt k) cs) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      polynomials (Table.complete L u) k pre t = P)
    (bd : Bound L k initial.1 req (L.take (j.val+1)) Binding.extra)
    {poly : Array FE2} {out : Array Packed674.Sample} {last : Cursor}
    (auth : Reader.AuthAt L (tree k) initial.1 cs poly req out last) (width : LeafReader)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    Seed.threshold k + 21 ≤
      (sites k (L.take (j.val+1)) initial.1 (coordinates (Table.complete L u) k) cs P).card := by
  obtain ⟨ps,z,draw,len,ev⟩ := auth.draw
  have evidence : Packed674.Wire.Evidence (tree k) initial.1 L cs poly ps z #[] out := by
    unfold Reader.EvidenceAt at ev
    split at ev
    next eq => rw [eq]; exact width ev poly
    next => exact ev
  let x := coordinates (Table.complete L u) k
  let S := sites k (L.take (j.val+1)) initial.1 x cs P
  let extraSet := Binding.extra k (drawPrefix L req) initial.1
  have sampled := Machine.sampled x P (completed_points L u k) evidence early finalEq
  have bound := positions_bound evidence
  have anchor : Anchored L req.state := ⟨_,auth.anchor.extend _,auth.mem⟩
  have covered : ∀ p ∈ ps, p ∈ S.image Fin.val ∪ extraSet := by
    intro p hp
    by_cases ex : p ∈ extraSet
    · exact mem_union_right _ ex
    let i : Position k := ⟨p,bound p hp⟩
    obtain ⟨row,op,eq⟩ := sampled i hp
    obtain ⟨opened,clear⟩ := bd.paths anchor draw len i hp ex row op
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,row,clear.row opened,eq⟩,rfl⟩)
  obtain ⟨d,mem,_⟩ := paid14 draw
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
  rw [← List.singleton_append,← List.append_assoc] at eq
  have sep : ¬ IsMerkleSize req.query.size := by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    intro hm
    have := hm.gt_request
    omega
  have preEq := drawPrefix_eq clean eq
  refine Policy.quota clean sel h.hist h.len sep eq draw S extraSet ?_ ?_ covered
  · rw [← preEq]; exact bd.small
  obtain ⟨s,tr⟩ := h.past
  have hist := h.hist.prefix clean eq
  obtain ⟨q,hq⟩ := h.prev pre hist
  rw [List.append_assoc] at eq
  have hp := fixed _ _ eq hist
  have hr := tr.rootAt clean (draw_late k).1 seed a eq hq
  have hf := tr.frozen clean (draw_late k).1 seed a eq hq entry
  have hc := tr.challengesAt (draw_late k).2 cap
  change drawSites (Table.complete L u) k pre req.query t = _
  unfold drawSites
  dsimp only
  rw [hf,hr,hc,hp]
  unfold extraSet
  rw [preEq]
end
end Packed674.Columns14.Transcript

end

/-! ## LayerRecovery -/

section
namespace Packed674.Columns14.Transcript
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece View queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
open Binding Multiproof.TruncatedMerkle
open scoped NNReal
variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment keys}
    {st : Packed674.Wire.State} {c w : Cursor} {j : Fin L.length} {b : BEEP.Block} {W : Weight}

def selectedMessage (u : Assignment keys) (k : Fin 3) (L : Log) (j : Fin L.length)
    (root : Digest) (b : BEEP.Block) :=
  Seed.select (coordinates (Table.complete L u) k) (rowsBefore L k (j.val+1) root) b.first.data.cs

attribute [local irreducible] route Table.complete coordinates sites drawSites bindingCost
theorem DrawHistory.recover (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (safe : ¬Packed674.Late.Bad L) (size : L.length ≤ logCap)
    (cost : bindingCost retro L < 1) (sel : Selected route.events L u)
    (seed : Seeded L k st.1 c w) (a : At L v (Policy.seedAt k+30) w.st)
    (posted : Policy.Posted route (Table.complete L u) L j k st b W)
    (cap : Captured L v (Policy.blockAt k) b.challenges) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      polynomials (Table.complete L u) k pre t = P)
    {poly high : Array FE2} {out : Array Packed674.Sample} {last : Cursor}
    (auth : Reader.AuthAt L (tree k) st.1.1 b.challenges poly req out last) (width : LeafReader)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (eq : Seed.Equations L k st b W P)
    (rootBytes : Input.RootBytes k π st.1.1) (highBytes : Input.HighBytes k π high)
    (lo : Nat → E2) (repr : Input.polynomial k lo (highE high) = P)
    (visible : Packet.HiddenOK k (L.take (j.val+1)) L st.1.1 (Table.complete L u) b P) :
    let T := selectedMessage u k L j st.1.1 b
    W T = st.2.1.toE2 ∧ Input.LayerFacts π L k b high P T := by
  have good : ¬(ragBadTop28 L ∨ retro L) := by
    intro bad
    rw [bindingCost,ite_eq_left bad] at cost
    exact lt_irrefl _ cost
  have bd := bind_tree clean safe size h seed a posted.root (fun bad => good (.inl bad))
    (fun bad => good (.inr bad))
  have large := h.coverage clean sel seed a posted.root cap P fixed bd auth width early finalEq
  have deg := Seed.fits k lo (highE high)
  rw [repr] at deg
  obtain ⟨value,matched⟩ := posted.recover sel clean eq deg large visible
  exact ⟨value,j,_,_,rootBytes,highBytes,posted.root,matched⟩
end
end Packed674.Columns14.Transcript

end
