import Joint
import SparsePack005
import Lvm6Inner4Node
import Matrix
section
namespace Packed674.Unified
open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm
open Lvm6.V
open Lvm (FE2)
open Lvm6.Inner4Ary.Whir4Ext (fTree4Leaf fSponge4Pure fTyped4Pure glueF2 fFin4 ofVF)
set_option autoImplicit false
def commitF : VF (List FClaim) :=
  VF.bind (fCommit 22 194) fun _ =>
  VF.bind (fDraws 44) fun zv =>
  VF.bind fReadF fun y1 =>
  VF.bind fReadF fun y2 =>
  VF.pure [pcF (zv.take 22, y1), pcF (zv.drop 22, y2)]
def sliceF (b : Bool) (s : SliceF) : SliceF :=
  ⟨s.pt ++ [if b then 1 else 0], s.s⟩
def extendF (b : Bool) (c : FClaim) : FClaim :=
  ⟨fun p => c.f (p.take 21) * eqPtF [if b then 1 else 0] (p.drop 21), c.v⟩
theorem sliceF_dec (b : Bool) (s : SliceF) :
    (sliceF b s).dec = extendSlice b s.dec := by
  cases b <;> simp [sliceF, SliceF.dec, extendSlice, bit]
theorem extendF_dec (b : Bool) (c : FClaim) :
    (extendF b c).dec = extendClaim 21 b c.dec := by
  refine Prod.ext ?_ rfl
  funext x
  cases b <;> simp [extendF, FClaim.dec, extendClaim, bit, toE2_eqPtF,
    ← List.map_take, ← List.map_drop, Function.comp_def, FE2.toE2_ofE2]
def batchFJoint (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.bind fSep fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun answers =>
  VF.guard (powHead 17 answers) (VF.pure (claimOf6F sl st (ringOut6F answers)))
@[inline] def laneFJoint (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    if s < 128 then
      if s < 98 then FE2.ofK (rowWordF π r o (193 - s)) else 0
    else
      match leaf4LaneIdx (s - 128) with
      | some k => FE2.ofK (rowWordF π r o (95 - k))
      | none => 0
def padF22 (y : List FE2) : List FE2 := List.ofFn fun i : Fin 22 => y.getD i 0
def openingF (cl : FClaim) : VF Bool :=
  let φ0 : List FE2 → FE2 := fun y => cl.f ((padF22 y).drop 8 ++ (padF22 y).take 8)
  Lvm6.V.VF.bind (fRounds 16 8) fun rs =>
  Lvm6.V.VF.bind (fE2Reads 8) fun hi =>
  Lvm6.V.VF.bind fSep fun _ =>
  Lvm6.V.VF.bind (fCommit 20 64) fun _ =>
  Lvm6.V.VF.bind (fDraws 28) fun zv =>
  Lvm6.V.VF.bind fReadF fun y =>
  Lvm6.V.VF.bind fReadF fun y' =>
  Lvm6.V.VF.bind (fGrp 21 5) fun qv =>
  Lvm6.V.VF.bind (fGrp 16 0) fun lv =>
  Lvm6.V.VF.bind (fQuery 0 (posListF 22 5 27 qv)) fun r => fun π tr =>
    let lam := lv.getD 0 0
    let cSum := lam * (psum lam (fun k => valAtF 14 8 rs hi (posNF 22 5 qv k) (laneFJoint π r r.os[k]?)) 27).1
    let σ1 := foldsCF 8 rs cl.v + lam * y + lam * lam * y' + cSum
    let φ1 := glueF2 (fun z => φ0 (alphasF 8 rs ++ z)) (zv.take 14) (zv.drop 14) lam (posNF 22 5 qv)
    fFin4 φ1 σ1 π tr
def programF (x y : Hdr4) : VF Bool :=
  VF.bind commitF fun c0 =>
  VF.bind (fTree4Leaf y) fun t =>
  VF.bind (fSponge4Pure true) fun s =>
  VF.bind (fTyped4Pure true x) fun ty =>
  VF.bind (batchFJoint [sliceF true t.1, sliceF false s.1]
    (c0 ++ t.2.map (extendF true) ++ (s.2 ++ ty).map (extendF false))) openingF
def decision (h : Header) (events : List NV4) : Bool :=
  runVF4 (ofVF (programF (nodeHeader h) (treeHeader h))) h.wire events &&
    guardInner4All && Lvm6.Inner4Ary.Node.ksRegAffInner4B
theorem decision_checks {h : Header} {events : List NV4} (ok : decision h events = true) :
    runVF4 (ofVF (programF (nodeHeader h) (treeHeader h))) h.wire events = true ∧
    guardInner4All = true ∧ Lvm6.Inner4Ary.Node.ksRegAffInner4B = true := by
  simpa only [decision,Bool.and_eq_true,and_assoc] using ok
def verifier := verify (replay decision)
theorem queries (vk c : Digest) (π : Proof) (H : ByteArray → Digest) :
    ((verifier vk c π).queries H).length ≤ 1585 :=
  verify_queries decision vk c π H
end Packed674.Unified
end
section
section
namespace Trial.Replay
open RecursionFast Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm
open Lvm6.V
open Lvm (FE2)
open Lvm6.Inner4Ary.Whir4Ext (fTree4Leaf fSponge4Pure fTyped4Pure ofVF)
open Packed674.Unified
set_option autoImplicit false
set_option maxRecDepth 10000
def cfg : Config := ⟨20,31,20,20,20,true,22,6⟩
def plan := planOnly4 cfg.shape.levels headerBytes (items cfg.shape)
def lengths76 := 7 :: (32 + headerBytes) :: wireLengths cfg.shape.levels (items cfg.shape) 0
def lane76 (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o =>
    let read := fun j => FE2.ofK (rowWordF π r o j)
    if s < 49 then read (96-s)
    else if s < 64 then 0
    else if s < 96 then read (47-(s-64))
    else if s < 128 && s%8 < 4 then read (15-((s-96)/8*4+s%8))
    else 0
def glue76 (φ : List FE2 → FE2) (z1 z2 : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF 15 z1 y + lam * lam * eqLF 15 z2 y +
    lam * (psum lam (fun k => colLF 15 (nwF (kOfNat (pk k))) y) 31).1
def finRows76 (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 20, foldRowF (FE2.ofK (kOfNat (posNF 20 6 qv k))) 6 rs
        (laneF false π r r.os[(k : ℕ)]?) 0 = fpolyEvalF 9 6 s (nwF (kOfNat (posNF 20 6 qv k))))
def fin76 (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 16 6) fun rs =>
  VF.bind (fE2Reads 518) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrp 20 3) fun qv =>
  VF.bind (fQuery 1 (posListF 20 6 20 qv)) fun r => fun π tr =>
    if finRows76 π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 6 rs ++ y)) (mleLF 9 s) 9 [] (foldsCF 6 rs σ) π tr
    else none
def open76 (cl : FClaim) : VF Bool :=
  let φ0 : List FE2 → FE2 := fun y => cl.f ((padF22 y).drop 7 ++ (padF22 y).take 7)
  VF.bind (fRounds 16 7) fun rs =>
  VF.bind (fE2Reads 7) fun hi =>
  VF.bind fSep fun _ =>
  VF.bind (fCommit 20 128) fun _ =>
  VF.bind (fDraws 30) fun zv =>
  VF.bind fReadF fun y =>
  VF.bind fReadF fun y' =>
  VF.bind (fGrp 20 6) fun qv =>
  VF.bind (fGrp 16 0) fun lv =>
  VF.bind (fQuery 0 (posListF 22 5 31 qv)) fun r => fun π tr =>
    let lam := lv.getD 0 0
    let cSum := lam * (psum lam (fun k => valAtF 15 7 rs hi (posNF 22 5 qv k) (lane76 π r r.os[k]?)) 31).1
    let σ1 := foldsCF 7 rs cl.v + lam * y + lam * lam * y' + cSum
    let φ1 := glue76 (fun z => φ0 (alphasF 7 rs ++ z)) (zv.take 15) (zv.drop 15) lam (posNF 22 5 qv)
    fin76 φ1 σ1 π tr
def commit76 : VF (List FClaim) :=
  VF.bind (fCommit 22 97) fun _ =>
  VF.bind (fDraws 44) fun zv =>
  VF.bind fReadF fun y1 =>
  VF.bind fReadF fun y2 =>
  VF.pure [pcF (zv.take 22, y1), pcF (zv.drop 22, y2)]
def program76 (x y : Hdr4) : VF Bool :=
  VF.bind commit76 fun c0 =>
  VF.bind (fTree4Leaf y) fun t =>
  VF.bind (fSponge4Pure true) fun s =>
  VF.bind (fTyped4Pure true x) fun ty =>
  VF.bind (batchFJoint [sliceF true t.1, sliceF false s.1]
    (c0 ++ t.2.map (extendF true) ++ (s.2 ++ ty).map (extendF false))) open76
def replay76 (h : Header) : OProg Bool :=
  let params : ByteArray := ⟨#[3,17,22,97,7,6,22,20,6,6,31,20,20,20,16,16,
      17,16,2,2,24,12,8,44,0,0,0,0,0,0,0,0]⟩
  if h.wire.size = 161872 && h.wire.extract 920 952 == params &&
      h.A == nodeStmt (nodeHeader h).c' (nodeHeader h).h &&
      h.B == leafStmt (treeHeader h).h (2^17) then
    .query ⟨q0Inner4.toArray⟩ fun a =>
      .query (Lvm.digestBytes a ++ transcriptHeader h) fun st =>
        walk4 h.wire cfg.shape.levels (items cfg.shape) ⟨headerBytes, ByteArray.empty, st, [], [], []⟩
          fun ns => .ret (decide (ns.off = h.wire.size) &&
            runVF4 (ofVF (program76 (nodeHeader h) (treeHeader h))) h.wire ns.acc &&
            guardInner4All && Lvm6.Inner4Ary.Node.ksRegAffInner4B)
  else .ret false
end Trial.Replay
end
section
namespace Trial
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm6 Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Node.Dep
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
variable {c : Ctx} {M : Mem} {P : List PE6} {o : Open4Q} {ds : Array Nat} {pt : Ptr}
theorem route_words (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {j l : Nat} (hj : j < ds.size) (hl : l < 4) :
    M.k (ansLane6 P (o.pd0+j) + l) = kOf (ds[j]! >>> (64*l)) := by
  unfold route at h
  obtain ⟨_,hd,_⟩ := ok_bind h
  obtain ⟨_,hw⟩ := ok_forN hd j hj
  obtain ⟨_,hw⟩ := ok_forN hw l hl
  exact assertEqK_spec' hw on
def StreamAt (M : Mem) (P : List PE6) (o : Open4Q) (n : Nat) (ws : List Word) :=
  ∀ j < n, ∀ l < 4,
    let a := ansLane6 P (o.pd0+j) + l
    M.k a = laneK ws a
theorem route_bits (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j n : Nat} (hj : j < ds.size) (hn : n < 256) :
    ansBit6 P ws (o.pd0+j) n = ds[j]!.testBit n := by
  have hl : n / 64 < 4 := by omega
  have hw := route_words h on hj hl
  rw [read j hj _ hl] at hw
  have hv := congrArg (fun x : FK => x.val.toNat) hw
  change QLink.lw ws (ansLane6 P (o.pd0+j) + n / 64) =
    (ds[j]! >>> (64*(n/64))) % 2^64 at hv
  rw [ansBit6, hv, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
  simp [Nat.mod_lt n (by decide : 0 < 64)]
theorem position_at {j : Nat} (hj : j < o.t) :
    (positions o ds)[j]! = (ds[j/o.per]! >>> (j%o.per*o.h)) % 2^o.h := by
  unfold positions
  rw [getElem!_pos _ _ (by simpa using hj), Array.getElem_map, Array.getElem_range]
theorem route_digit (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j : Nat} (hj : j < o.t) (hd : j/o.per < ds.size)
    (fit : j%o.per*o.h + o.h ≤ 128) (s k : Nat) (hk : s+k ≤ o.h) :
    ((positions o ds)[j]! >>> s) % 2^k =
    posL6 P ws (o.pd0+j/o.per) (j%o.per*o.h+s) k := by
  rw [position_at hj, posL6_eq P ws ds[j/o.per]! _ _ k
    (fun n _ hn => route_bits h on read hd (by omega))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]
  by_cases hi : i < k
  · simp [hi, show s+i < o.h by omega]
  · simp [hi]
theorem route_sound (h : Ok c M (route P o ds) pt) (on : M.k (pbC + 1) = 1)
    {ws : List Word} (read : StreamAt M P o ds.size ws)
    {j : Nat} (hj : j < o.t) (hd : j/o.per < ds.size)
    (fit : j%o.per*o.h + o.h ≤ 128)
    (hp : 1 ≤ o.path4) (hh : o.h = 2 * o.path4 + 6) :
    M.k (eLane6 P o.i0 + posStride4 o * j) = kOf o.row ∧
    (∀ l < 4,
      M.k (eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l) =
        M.k (eLane6 P o.ce + 5 +
          capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l)) ∧
    (∀ lvl < o.path4,
      let leafW := eLane6 P o.i0 + posStride4 o * j
      let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
      let prevW := if lvl = 0 then leafW + 1 + o.row / 8
                   else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
      let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
      M.k nodeW = kOf nodePayloadBytes4W ∧
      ∀ l < 4, M.k (prevW + l) = M.k (nodeW + 1 + 4 * slot + l)) := by
  have digit := route_digit h on read hj hd fit
  unfold route at h
  obtain ⟨_,_,hr⟩ := ok_bind h
  obtain ⟨_,hr,_⟩ := ok_bind hr
  obtain ⟨_,hr⟩ := ok_forN hr j hj
  obtain ⟨_,hl,hr⟩ := ok_bind hr
  obtain ⟨_,hn,hc⟩ := ok_bind hr
  have mul := Nat.mul_comm j (posStride4 o)
  refine ⟨?_,?_,?_⟩
  · rw [← mul]
    exact assertEqK_spec' hl on
  · intro l hlt
    obtain ⟨_,he⟩ := ok_forN hc l hlt
    have top := digit (2*o.path4) 6 (by omega)
    rw [Nat.mod_eq_of_lt] at top
    · rw [← top, ← mul]
      have eq := assertEqKK_spec he.1 he.2 on
      rw [show eLane6 P o.i0 + (5 + o.row / 8) + j * posStride4 o +
            nodeStride4 * (o.path4 - 1) + 17 + l =
          eLane6 P o.i0 + j * posStride4 o + 5 + o.row / 8 + 21*o.path4 - 4 + l by
            unfold nodeStride4; omega]
      exact eq
    · rw [position_at hj, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
        ← Nat.pow_add, Nat.add_comm 6, ← hh]
      exact Nat.mod_lt _ (by positivity)
  · intro lvl hlt
    obtain ⟨_,hn⟩ := ok_forN hn lvl hlt
    obtain ⟨_,hv,he⟩ := ok_bind hn
    dsimp only
    rw [← mul, ← digit (2*lvl) 2 (by omega)]
    have addr : eLane6 P o.i0 + j * posStride4 o + (5 + o.row/8) + nodeStride4 * lvl =
        eLane6 P o.i0 + j * posStride4 o + 5 + o.row/8 + lvl*21 := by
      unfold nodeStride4; omega
    rw [addr]
    refine ⟨assertEqK_spec' hv on, ?_⟩
    intro l hl
    obtain ⟨_,he⟩ := ok_forN he l hl
    have eq := assertEqKK_spec he.1 he.2 on
    generalize eLane6 P o.i0 + j * posStride4 o = x at *
    unfold nodeStride4
    split <;> convert eq using 3 <;> omega
end Trial
end
section
namespace Trial.Auth
open RecursionFast LeanVM.Parameters
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Link4
open Lvm6 Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Asm Lvm6.Node.Dep Lvm6.QK Lvm6.QD
open Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
theorem linked {c : Ctx} {M : Mem} {P : List PE6} {os : List Open4Q}
    {lay : Layout6} {ws : List Word} {pt : Ptr}
    (hQ : QOk4 P os lay) (zero : lay.sb = 0)
    (flag : M.k lay.fg = 1) (on : M.k (pbC + 1) = 1)
    (stream : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x)
    (hws : 2 ^ lay.m ≤ ws.length) (hL8 : hashedLen6 P % 8 = 0)
    (hOB : ∀ o ∈ os, eLane6 P o.i0 + posStride4 o * o.t ≤ 2 ^ lay.m ∧
      eLane6 P o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2 ^ lay.m)
    (table : Ok c M (directTable P lay) pt)
    (routes : ∀ o ∈ os, ∃ ds q, Ok c M (route P o ds) q ∧
      StreamAt M P o ds.size ws ∧
      ∀ j < o.t, j/o.per < ds.size ∧ j%o.per*o.h + o.h ≤ 128) :
    LaneLink4 P os ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  have hS : ∀ x < 2 ^ lay.m, M.k (lay.sb + x) = laneK ws x := stream
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv hm => lw_of_kOf hv (by rw [← hS a ha, hm])
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb hm => lw_of_laneK (by rw [← hS a ha, ← hS b hb, hm])
  have QE : ∀ e ∈ qltEntries6 P lay, M.k e.1 = kOf e.2.2 ∧ ∀ l < 4, M.k (e.1 + 1 + l) = M.k (e.2.1 + l) := by
    exact fun _ he => directTable_spec table flag he
  have hC0m : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hC1m : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay := by
    simp [qltEntries6]
  have hPosLt : ∀ o ∈ os, ∀ j < o.t, ∀ l, l < 4 →
      eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l < 2 ^ lay.m := by
    intro o ho j _ l hl
    have hlt64 : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6 < 2 ^ 6 :=
      posL6_lt _ _ _ _ _
    have hcapLe : capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) ≤ capChunkOffset4 63 := by
      unfold capChunkOffset4 capChunkStride4
      omega
    have := (hOB o ho).2
    omega
  have hOpenEv : ∀ o ∈ os, ∀ j < o.t,
      lw ws (eLane6 P o.i0 + posStride4 o * j) = o.row ∧
      (∀ lvl < o.path4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let nodeW := leafW + (5 + o.row / 8) + nodeStride4 * lvl
        let prevW := if lvl = 0 then leafW + 1 + o.row / 8 else leafW + (5 + o.row / 8) + nodeStride4 * (lvl - 1) + 17
        let slot  := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2
        lw ws nodeW = nodePayloadBytes4W ∧
        ∀ l < 4, lw ws (prevW + l) = lw ws (nodeW + 1 + 4 * slot + l)) ∧
      (∀ l < 4,
        let leafW := eLane6 P o.i0 + posStride4 o * j
        let topW  := leafW + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17
        let capIdx := posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6
        lw ws (topW + l) = lw ws (eLane6 P o.ce + 5 + capChunkOffset4 capIdx + l)) := by
    intro o ho j hj
    obtain ⟨ds,q,hr,read,hfit⟩ := routes o ho
    obtain ⟨hp1, hhh, _, hrow64⟩ := hQ.opens o ho
    have facts := route_sound hr on read hj (hfit j hj).1 (hfit j hj).2 hp1 hhh
    obtain ⟨hleaf, hcap, hnd⟩ := facts
    have hob := (hOB o ho).1
    have hps_le : posStride4 o * (j + 1) ≤ posStride4 o * o.t := Nat.mul_le_mul_left _ hj
    have hps_exp : posStride4 o * (j + 1) = posStride4 o * j + ((5 + o.row / 8) + nodeStride4 * o.path4) := by
      unfold posStride4; ring
    refine ⟨?_, fun lvl hlvl => ?_, fun l hl => ?_⟩
    · refine LV _ o.row (by omega) hrow64 ?_
      simpa only [zero,Nat.zero_add] using hleaf
    · obtain ⟨hnL, hnE⟩ := hnd lvl hlvl
      have hnodeLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * lvl + 17 ≤ 2 ^ lay.m := by
        have hmul : nodeStride4 * (lvl + 1) ≤ nodeStride4 * o.path4 := Nat.mul_le_mul_left _ hlvl
        have : nodeStride4 * (lvl + 1) = nodeStride4 * lvl + 21 := by unfold nodeStride4; ring
        omega
      have hslotLt : posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * lvl) 2 < 4 := posL6_lt _ _ _ _ _
      refine ⟨LV _ nodePayloadBytes4W (by omega) (by unfold nodePayloadBytes4W; decide) ?_, fun l hl => ?_⟩
      · simpa only [zero,Nat.zero_add] using hnL
      · have hE := hnE l hl
        cases lvl with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte] at hE hslotLt ⊢
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [zero,Nat.zero_add,Nat.add_assoc] using hE
        | succ lvl' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hE ⊢
          have hnodePrev : nodeStride4 * lvl' + 21 = nodeStride4 * (lvl' + 1) := by
            unfold nodeStride4; ring
          refine LE _ _ (by omega) (by omega) ?_
          simpa only [zero,Nat.zero_add,Nat.add_assoc] using hE
    · have htopLt : eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l < 2 ^ lay.m := by
        have : nodeStride4 * (o.path4 - 1) + 21 = nodeStride4 * o.path4 := by
          unfold nodeStride4; omega
        omega
      refine LE _ _ htopLt (hPosLt o ho j hj l hl) ?_
      have hc := hcap l hl
      have hL1 : lay.sb + (eLane6 P o.i0 + posStride4 o * j + (5 + o.row / 8) + nodeStride4 * (o.path4 - 1) + 17 + l) =
          lay.sb + eLane6 P o.i0 + (5 + o.row / 8) + posStride4 o * j + nodeStride4 * (o.path4 - 1) + 17 + l := by omega
      have hL2 : lay.sb + (eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l) =
          lay.sb + eLane6 P o.ce + 5 + capChunkOffset4 (posL6 P ws (o.pd0 + j / o.per) (j % o.per * o.h + 2 * o.path4) 6) + l := by omega
      rw [hL1, hL2]
      simpa only [zero,Nat.zero_add] using hc
  refine ⟨⟨?_, ?_, ?_, ?_, fun o ho j hj => (hOpenEv o ho j hj).1,
    fun o ho j hj lvl hlvl => (hOpenEv o ho j hj).2.1 lvl hlvl,
    fun o ho j hj l hl => (hOpenEv o ho j hj).2.2 l hl⟩, ?_⟩
  · have := hQ.hT; omega
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC0m
    exact LV 0 lane0C (by omega) b5 (by simpa using (QE _ hC0m).1)
  · obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hC1m
    exact LV 1 lane1C6 (by omega) b5 (QE _ hC1m).1
  · intro i hi st g hk
    have hmem : (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
      have hgi : P[i] = P.getD i default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      apply List.mem_append_left; apply List.mem_append_right
      rw [List.mem_filterMap]
      exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
        by simp only [hgi, hk]⟩
    obtain ⟨-, -, b3, b4, b5⟩ := hQ.qbound _ hmem
    dsimp only at b3 b4 b5
    obtain ⟨hL, hE⟩ := QE _ hmem
    refine ⟨LV _ _ (by omega) b5 hL, fun l hl => ?_⟩
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
        show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact hE l hl
  ·
    intro q hq1 hq2
    have hdiv : hashedLen6 P / 8 ≤ q / 8 := Nat.div_le_div_right hq1
    have hq_lt : q / 8 - hashedLen6 P / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) - hashedLen6 P / 8 := by
      have : q / 8 < 17 * Lvm.QLink.nBlk (hashedLen6 P) := by omega
      omega
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hq_lt, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by omega]⟩
    obtain ⟨-, -, b3, -, b5⟩ := hQ.qbound _ hm
    have hv := LV (q / 8) _ (by omega) b5 (QE _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (by omega)
    rw [show 8 * (q / 8) + q % 8 = q by omega, hv, padLane_byte _ _ _ (by omega),
      show 8 * (q / 8) + q % 8 = q by omega] at hb
    exact hb
open Trial.Replay (cfg plan)
def openings := opensOnly4 cfg.shape.levels (items cfg.shape)
theorem geometry : plan4OkB plan openings = true ∧ hashedLen6 plan = 277144 ∧
    plan.length = 1624 := by decide +kernel
theorem schedule_checks :
    nonFsCovered4B plan openings = true ∧ openSliceLens4B plan openings = true ∧
    (qltEntries6F plan ⟨0,0,0,0,16,6,11,0⟩).length ≤ 2^11 ∧
    openings.all (fun o => decide (1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
      o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
      o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
      eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
      eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16)) = true ∧
    (List.range openings.length).all (fun k =>
      decide ((openings.getD k default).pd0 + nDraws4 openings k ≤ plan.length)) = true ∧
    plan.all (fun e => match e.k with | .fs _ g => decide (g ≤ 64) | _ => true) = true := by
  decide +kernel
theorem open_bounds {o : Open4Q} (ho : o ∈ openings) :
    1 ≤ o.i0 ∧ 1 ≤ o.path4 ∧ o.h = 2 * o.path4 + 6 ∧
    o.row % 8 = 0 ∧ o.row < 2 ^ 64 ∧ o.per * o.h ≤ 128 ∧ 0 < o.per ∧
    o.i0 + o.t * (1 + o.path4) ≤ plan.length ∧
    eLane6 plan o.i0 + posStride4 o * o.t ≤ 2^16 ∧
    eLane6 plan o.ce + 5 + capChunkOffset4 63 + 4 ≤ 2^16 :=
  of_decide_eq_true (List.all_eq_true.mp schedule_checks.2.2.2.1 o ho)
theorem layout_ok : QOk4 plan openings Cost.layout := by
  refine qOk4_of_plan4OkB geometry.1 rfl schedule_checks.2.2.1
    (by rw [geometry.2.1]; decide) (by rw [geometry.2.1]; decide) ?_
  intro o ho
  obtain ⟨_,p,h,a,r,_⟩ := open_bounds ho
  exact ⟨p,h,a,r⟩
end Trial.Auth
end
end
