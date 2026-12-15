-- Bipartite 224-bit driver & replay refinement (`climbNBip`, `openNBip`, `PNBip`, `VS6MBip`,
-- `VS6MBip_eq`, `runWBip_congr`, `replay_refinesMBip`) connecting compact Shape-B verification
-- directly to `Lvm.Bip.VBip (schemePM ...) (fun _ => .bip224)`.
import BipartitePotential
import Lvm6VReplay

set_option autoImplicit false

namespace Lvm.Bip

open RecursionFast LeanVM.Parameters Lvm.Replay Lvm6.V
open Lvm.FS hiding PS
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## Bipartite driver primitives (`climbNBip`, `openNBip`, `PNBip`, `VS6MBip`) -/

/-- Bipartite 224-bit climb starting at `level` above the leaf (`level = 0` directly above leaf):
trims current digest to 224 bits (zeroing bytes `24..27`), orders `(cur, sib)` by `q % 2`,
and appends `[0x01]` on even `level` (`65 B`) or `[0x02, 0x02]` on odd `level` (`66 B`). -/
def climbNBip (π : ByteArray) : Nat → Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | _, 0, d, _, off, k => k d off
  | level, n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let cur := Lvm.digestBytes (trimDigest224 d)
    let pair := if q % 2 = 0 then cur ++ π.extract off (off + 32)
      else π.extract off (off + 32) ++ cur
    let tagged := if level % 2 = 0 then pair.push 1 else (pair.push 2).push 2
    .query tagged fun d' => climbNBip π (level + 1) n d' (q / 2) (off + 32) k

/-- Open positions in order under the bipartite 224-bit Merkle tree: leaf query is `row ++ [0x00]`,
followed by `climbNBip π 0 (ht - lv)` and cap check. -/
def openNBip (π : ByteArray) (co ht lv lb : Nat) :
    List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query ((π.extract off (off + lb)).push 0) fun d₀ =>
      climbNBip π 0 (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openNBip π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

/-- Bipartite driver primitives: identical to `Lvm6.V.PN` except `opn` uses `openNBip`. -/
def PNBip (π : ByteArray) (L : List Lev) : Prims NStep where
  skip := (PN π L).skip
  seq := (PN π L).seq
  rd := (PN π L).rd
  draw := (PN π L).draw
  cap := (PN π L).cap
  reset := (PN π L).reset
  opn := fun i ns k =>
    match ns.caps[i]? with
    | none => .ret false
    | some (co, ht, w) =>
      let lv := capOfL L ht w
      let oc := occL L ht w
      let lb := 8 * min oc w
      openNBip π co ht lv lb ns.ps ns.off fun off' os =>
        k { ns with off := off', acc := .rows i ns.ps w oc lb os :: ns.acc }

def driveNBip (π : ByteArray) (L : List Lev) (s : List Lvm6.V.Item) : NStep := (PNBip π L).walk L s

/-- Unpacked bipartite Shape-B driver (`VS6M` with `driveNBip`). -/
def VS6MBip (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) : OProg Bool :=
  if hdrLen sh ≤ π.size then
    if hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => driveNBip π sh.levs sh.sched ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

/-! ## `runWBip` congruence -/

section CongrBip
variable {S T : Scheme} (hrw : S.rw = T.rw) (hE : S.decE = T.decE) (hc : S.chal = T.chal)
  (hcap : S.capOf = T.capOf) (hocc : S.occ = T.occ) (hK : S.decK = T.decK)
include hrw hE hc hcap hocc hK

theorem runWBip_congr (m : BipMode) :
    ∀ (p : VerifierProgram Bool) (n : Nat) (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes), runWBip S m n p st buf caps body = runWBip T m n p st buf caps body := by
  have hcb : S.capBytes = T.capBytes := by funext ht w; simp only [Scheme.capBytes, hcap]
  have hci : S.capI = T.capI := by funext ht w b; simp only [Scheme.capI, Scheme.capBytes, hcap]
  have hoa' : ∀ ci ps body, openAllBip S m ci ps body = openAllBip T m ci ps body := by
    intro ci ps
    induction ps with
    | nil => intro; rfl
    | cons p ps ih =>
      intro body
      cases m
      · simp only [openAllBip, openOneBip, Scheme.openOne, Scheme.lb, Scheme.padRow, hocc, hK, ih]; rfl
      · simp only [openAllBip, openOneBip, Scheme.lb, Scheme.padRow, hocc, hK, ih]; rfl
  have hoa : openAllBip S m = openAllBip T m := by funext ci ps body; exact hoa' ci ps body
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body
    simp only [runWBip, hrw, hE]; split_ifs <;> [rfl; exact ih _ _ _ _ _ _]
  | sample k ih =>
    intro n st buf caps body
    simp only [runWBip, hc]; split_ifs
    · exact congrArg (OProg.query _) (funext fun a => ih _ _ _ _ _ _)
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body
    simp only [runWBip, hcb, hci]; split_ifs <;> [rfl; exact ih _ _ _ _ _]
  | query i ps k ih =>
    intro n st buf caps body
    simp only [runWBip, hoa]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only; congr 1; funext o
      rcases o with _ | ⟨rows, rest⟩
      · rfl
      · exact ih rows _ _ _ _ _

end CongrBip

/-! ## Driver equality: `VS6MBip = VBip (scheme6VM ...) (fun _ => .bip224)` -/

section SimBip
variable (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) (π : ByteArray)

private def specAtBip (ns : NS) (p : VerifierProgram Bool) : OProg Bool :=
  runWBip (scheme6V sh vk dec) .bip224 ns.nr p ns.st (bl ns.buf) (capsV sh vk dec π ns.caps) ((bl π).drop ns.off)

private def HkBip (w : List Nat) (kN : NS → OProg Bool) (ks : Kt) : Prop :=
  ∀ ns, WOk sh vk dec w ns → kN ns = specAtBip sh vk dec π ns (ks ns.ps (ns.acc.map (NV.val π)))

private def SimBip (wf : List Nat) (nf : NStep) (f : St) : Prop :=
  ∀ w kN ks, HkBip sh vk dec π w kN ks → ∀ ns, WOk sh vk dec (wf ++ w) ns →
    nf ns kN = specAtBip sh vk dec π ns (f ns.ps (ns.acc.map (NV.val π)) ks)

private theorem SimBip.congr {wf wf' : List Nat} {nf : NStep} {f : St} (h : wf = wf')
    (hs : SimBip sh vk dec π wf nf f) : SimBip sh vk dec π wf' nf f := h ▸ hs

private theorem simBip_skip : SimBip sh vk dec π [] (PNBip π sh.levs).skip PS.skip :=
  fun _ _ _ hH ns hw => hH ns hw

private theorem simBip_seq {wf wg : List Nat} {nf ng : NStep} {f g : St}
    (hf : SimBip sh vk dec π wf nf f) (hg : SimBip sh vk dec π wg ng g) :
    SimBip sh vk dec π (wf ++ wg) ((PNBip π sh.levs).seq nf ng) (PS.seq f g) :=
  fun w kN ks hH ns hw =>
    hf (wg ++ w) (fun ns' => ng ns' kN) (fun ps acc => g ps acc ks) (fun ns' hw' => hg w kN ks hH ns' hw') ns
      (by rwa [List.append_assoc] at hw)

private theorem simBip_reset : SimBip sh vk dec π [] (PNBip π sh.levs).reset PS.reset :=
  fun _ _ _ hH ns hw => hH _ hw

private theorem simBip_rd (w : Nat) : SimBip sh vk dec π [w] ((PNBip π sh.levs).rd w) (PS.rd w) := by
  intro wr kN ks hH ns hw
  simp only [PNBip, PN, PS, specAtBip, runWBip]
  have hrw : (scheme6V sh vk dec).rw ns.nr = w := by simpa using hw 0 (by simp)
  rw [hrw, length_drop_bl]
  by_cases h : π.size - ns.off < w
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, hH]
    · simp only [specAtBip, bl_append, bl_extract', List.drop_drop, List.map_cons, NV.val] <;> rfl
    · exact WOk.drop sh vk dec (a := [w]) hw rfl

private theorem simBip_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    SimBip sh vk dec π [] ((PNBip π sh.levs).draw chk upd) (PS.draw chk upd) := by
  intro wr kN ks hH ns hw
  simp only [PNBip, PN, PS, specAtBip, runWBip]
  rw [size_bl]
  by_cases h : 32 + (bl ns.buf).length ≤ queryCap
  · rw [if_pos h, if_pos h]
    have hq : Lvm.digestBytes ns.st ++ ns.buf = toQ (ns.st.toList ++ bl ns.buf) :=
      ba_ext (by rw [bl_append, bl_digestBytes, bl_toQ])
    rw [hq]; congr 1; funext a
    have hN : LeanVM.Protocol.Verifier.eToNat ((scheme6V sh vk dec).chal a) = Lvm.answerBits a :=
      (Lvm.VEq.answerBits_eq a).symm
    rw [hN]
    by_cases hc : chk (Lvm.answerBits a) = true
    · simp only [hc, if_true]; rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl
    · simp only [hc]; rfl
  · rw [if_neg h, if_neg h]

private theorem simBip_cap (ht w : Nat) : SimBip sh vk dec π [] ((PNBip π sh.levs).cap ht w) (PS.cap ht w) := by
  intro wr kN ks hH ns hw
  simp only [PNBip, PN, PS, specAtBip, runWBip]
  have hcb : (scheme6V sh vk dec).capBytes ht w = 32 * 2 ^ capOfL sh.levs ht w := rfl
  have hpow := Nat.two_pow_pos (capOfL sh.levs ht w)
  rw [hcb, length_drop_bl]
  by_cases h : π.size < ns.off + 32 * 2 ^ capOfL sh.levs ht w
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), hH]
    · simp only [specAtBip, bl_append, bl_extract', List.drop_drop, capsV, List.map_append, List.map_cons,
        List.map_nil, NV.val]
    · exact WOk.same sh vk dec hw rfl

private theorem bl_push (b : ByteArray) (x : UInt8) : bl (b.push x) = bl b ++ [x] := by
  simp [bl, ByteArray.data_push]

theorem climbBip_eq : ∀ (m level : Nat) (d : Digest) (q off : Nat) (g : Option (Digest × Bytes) → OProg Bool),
    g none = .ret false →
    (climbBip level m d q ((bl π).drop off)).bind g =
      climbNBip π level m d q off fun top off' => g (some (top, (bl π).drop off')) := by
  intro m
  induction m with
  | zero => intro level d q off g _; rfl
  | succ m ih =>
    intro level d q off g hg
    simp only [climbBip, climbNBip]
    rw [length_drop_bl]
    by_cases h : π.size < off + 32
    · rw [if_pos (by omega), if_pos h]; exact hg
    · rw [if_neg (by omega), if_neg h]
      have hq : pathQueryBip level d (dg ((bl π).drop off)) (q % 2) =
          (let cur := Lvm.digestBytes (trimDigest224 d)
           let pair := if q % 2 = 0 then cur ++ π.extract off (off + 32)
             else π.extract off (off + 32) ++ cur
           if level % 2 = 0 then pair.push 1 else (pair.push 2).push 2) := by
        apply ba_ext
        have b : (dg ((bl π).drop off)).toList = ((bl π).drop off).take 32 := by
          apply List.ext_getElem
          · rw [Vector.length_toList, List.length_take, length_drop_bl]; omega
          · intro i hi hj
            simp only [Vector.getElem_toList, dg, Vector.getElem_ofFn, List.getElem_take]
            rw [List.getD_eq_getElem]
        dsimp only
        by_cases hl : level % 2 = 0 <;> by_cases w : q % 2 = 0 <;>
          simp only [pathQueryBip, hl, w, ite_true, ite_false, bl_toQ, bl_push, bl_append,
            bl_digestBytes, bl_extract', b, List.append_assoc, List.singleton_append]
      simp only [OProg.bind]; rw [hq]
      refine congrArg (OProg.query _) (funext fun d' => ?_)
      rw [List.drop_drop]
      exact ih (level + 1) d' (q / 2) (off + 32) g hg

theorem openAllBip_eq (co ht w : Nat) :
    ∀ (ps : List Nat) (off : Nat) (g : Option (List (List K) × Bytes) → OProg Bool) (kN : Nat → List Nat → OProg Bool),
    g none = .ret false →
    (∀ off' os, kN off' os = g (some (os.map fun o => padRowOf kOfBytes w (occL sh.levs ht w)
        (((bl π).drop o).take (8 * min (occL sh.levs ht w) w)), (bl π).drop off'))) →
    (openAllBip (scheme6V sh vk dec) .bip224 ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) ps ((bl π).drop off)).bind g =
      openNBip π co ht (capOfL sh.levs ht w) (8 * min (occL sh.levs ht w) w) ps off kN := by
  intro ps
  induction ps with
  | nil =>
    intro off g kN _ hk
    show _ = kN off []
    rw [hk]; rfl
  | cons p ps ih =>
    intro off g kN hg hk
    simp only [openAllBip, openNBip]
    rw [OProg.bind_assoc]
    simp only [openOneBip]
    have hlb : (scheme6V sh vk dec).lb ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) =
        8 * min (occL sh.levs ht w) w := rfl
    rw [hlb, length_drop_bl]
    by_cases h : π.size - off < 8 * min (occL sh.levs ht w) w
    · rw [if_pos h, if_pos h]; exact hg
    · rw [if_neg h, if_neg h]
      have hleaf : toQ (((bl π).drop off).take (8 * min (occL sh.levs ht w) w) ++ [0]) =
          (π.extract off (off + 8 * min (occL sh.levs ht w) w)).push 0 :=
        ba_ext (by rw [bl_toQ, bl_push, bl_extract'])
      rw [hleaf]; simp only [OProg.bind]
      refine congrArg (OProg.query _) (funext fun d₀ => ?_)
      rw [OProg.bind_assoc, List.drop_drop]
      have hci : ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).ht = ht := rfl
      have hcl : ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).lv = capOfL sh.levs ht w := rfl
      rw [hci, hcl]
      refine (climbBip_eq π _ 0 d₀ _ _ _ hg).trans ?_
      refine congrArg (climbNBip π 0 (ht - capOfL sh.levs ht w) d₀ (p % 2 ^ ht) (off + 8 * min (occL sh.levs ht w) w))
        (funext fun top => funext fun off' => ?_)
      simp only [OProg.bind]
      by_cases hc : capHit π co ht (capOfL sh.levs ht w) p top = true
      · rw [if_pos ((capHit_iff sh vk dec π co ht w p top).mpr hc), if_pos hc]
        simp only; rw [OProg.bind_assoc]
        refine ih off' _ _ hg ?_
        intro off'' os; rw [hk]; rfl
      · rw [if_neg (fun h' => hc ((capHit_iff sh vk dec π co ht w p top).mp h')), if_neg hc]
        exact hg

private theorem simBip_open (i : Nat) : SimBip sh vk dec π [] ((PNBip π sh.levs).opn i) (PS.opn i) := by
  intro wr kN ks hH ns hw
  simp only [PNBip, PS, specAtBip, runWBip, capsV, List.getElem?_map]
  rcases hc : ns.caps[i]? with _ | ⟨co, ht, w⟩
  · rfl
  · simp only [Option.map_some]
    refine (openAllBip_eq sh vk dec π co ht w ns.ps ns.off _ _ rfl ?_).symm
    intro off' os
    rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl

private theorem simBip_rep {wf : List Nat} {nf : NStep} {f : St} (hf : SimBip sh vk dec π wf nf f) :
    ∀ m, SimBip sh vk dec π (List.replicate m wf).flatten ((PNBip π sh.levs).rep nf m) (PS.rep f m)
  | 0 => simBip_skip sh vk dec π
  | m + 1 => simBip_seq sh vk dec π hf (simBip_rep hf m)

private theorem simBip_posRest (ht : Nat) :
    ∀ cs, SimBip sh vk dec π [] ((PNBip π sh.levs).posRest ht cs) (PS.posRest ht cs)
  | [] => simBip_skip sh vk dec π
  | _ :: cs => simBip_seq sh vk dec π (simBip_draw sh vk dec π _ _) (simBip_posRest ht cs)

private theorem simBip_item (it : Lvm6.V.Item) :
    SimBip sh vk dec π (widthsI it) ((PNBip π sh.levs).item sh.levs it) (PS.item sh.levs it) := by
  cases it with
  | E k => exact simBip_rep sh vk dec π (simBip_rd sh vk dec π 16) _
  | K k => exact simBip_rep sh vk dec π (simBip_rd sh vk dec π 8) _
  | cap i => exact simBip_cap sh vk dec π _ _
  | G g => exact simBip_seq sh vk dec π (simBip_rd sh vk dec π 8) (simBip_draw sh vk dec π _ _)
  | D k => exact SimBip.congr sh vk dec π (by simp [widthsI]) (simBip_rep sh vk dec π (simBip_draw sh vk dec π _ _) k)
  | B => exact simBip_draw sh vk dec π _ _
  | pos i g =>
    exact simBip_seq sh vk dec π (simBip_reset sh vk dec π) (simBip_seq sh vk dec π (simBip_rd sh vk dec π 8)
      (simBip_seq sh vk dec π (simBip_draw sh vk dec π _ _) (simBip_posRest sh vk dec π _ _)))
  | «open» i => exact simBip_open sh vk dec π i

private theorem simBip_walk : ∀ s, SimBip sh vk dec π (widths s) (driveNBip π sh.levs s) (PS.walk sh.levs s)
  | [] => simBip_skip sh vk dec π
  | it :: s => simBip_seq sh vk dec π (simBip_item sh vk dec π it) (simBip_walk s)

end SimBip

theorem VS6MBip_eq (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool)
    (F : ByteArray → List NV → Bool)
    (hF : ∀ π acc, F π acc = dec ((bl π).take (hdrLen sh)) (acc.map (NV.val π))) (c : Digest) (π : Proof) :
    VS6MBip m sh F vk c π = VBip (scheme6VM m sh vk dec) (fun _ => .bip224) c π := by
  unfold VS6MBip VBip
  rw [show (scheme6VM m sh vk dec).hdr π = hdr6 sh π from rfl]
  unfold hdr6
  by_cases h : hdrLen sh ≤ π.size
  · rw [if_pos h, if_pos h]; dsimp only
    have hx : π.extract 0 (hdrLen sh) = ⟨((bl π).take (hdrLen sh)).toArray⟩ :=
      ba_ext (by rw [bl_extract, List.drop_zero, Nat.sub_zero]; rfl)
    have hlen : ((bl π).take (hdrLen sh)).length = hdrLen sh := by
      rw [List.length_take, ← size_bl]; omega
    have henc : (enc6 ((bl π).take (hdrLen sh))).length = hdrLen sh := hlen
    have hpre : (scheme6VM m sh vk dec).preOk c (π.data.toList.take (hdrLen sh)) =
        (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
          decide (32 + hdrLen sh ≤ queryCap)) := by
      show (hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨((bl π).take (hdrLen sh)).toArray⟩ &&
          decide (32 + (enc6 ((bl π).take (hdrLen sh))).length ≤ queryCap)) = _
      rw [henc, leafStmtF_eq, nodeStmtF_eq, hx]
    rw [hpre]
    by_cases hok : (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap)) = true
    · rw [if_pos hok, if_pos hok]
      refine congrArg (OProg.query q0Q) (funext fun a₀ => ?_)
      have hseed : Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh) =
          (scheme6VM m sh vk dec).seedQ a₀ (π.data.toList.take (hdrLen sh)) := by
        apply ba_ext; rw [bl_append, bl_digestBytes, hx]; rfl
      rw [hseed]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      erw [Scheme.atS_eq (scheme6VM m sh vk dec) rfl]
      rw [runWBip_congr (S := scheme6VM m sh vk dec) (T := scheme6V sh vk dec) rfl rfl rfl rfl rfl rfl]
      refine simBip_walk sh vk dec π sh.sched [] (fun ns => .ret (F π ns.acc && decide (π.size ≤ ns.off)))
        (fun _ acc => .ret (dec ((bl π).take (hdrLen sh)) acc)) ?_ ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ ?_
      rotate_left
      · intro j hj
        simp only [List.append_nil] at hj ⊢
        show (widths sh.sched).getD (0 + j) 8 = _
        rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]
      intro ns _
      show OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)) =
        OProg.ret (dec ((bl π).take (hdrLen sh)) (ns.acc.map (NV.val π)) && ((bl π).drop ns.off).isEmpty)
      rw [hF, isEmpty_drop_bl]
    · rw [if_neg hok, if_neg hok]
  · rw [if_neg h, if_neg h]

/-! ## Replay refinement for `VBip _ (fun _ => .bip224)` -/

section RSimBip
variable (S : Scheme) (Lg : Log) (p0 : VerifierProgram Bool)

private def KGoodBip (ks : Kt) : Prop :=
  ∀ ps acc p n st buf caps body, Res p0 p acc →
    Acc Lg (runWBip S .bip224 n (ks ps acc) st buf caps body) →
    Acc Lg (runWBip S .bip224 n p st buf caps body)

private def RSimBip (f : St) : Prop :=
  ∀ ks, KGoodBip S Lg p0 ks → ∀ ps acc p n st buf caps body, Res p0 p acc →
    Acc Lg (runWBip S .bip224 n (f ps acc ks) st buf caps body) →
    Acc Lg (runWBip S .bip224 n p st buf caps body)

private theorem runWBip_fail_not (n : Nat) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes) :
    ¬ Acc Lg (runWBip S .bip224 n .fail st buf caps body) := by
  simp [Lvm6.V.Acc, runWBip, OProg.runLog]

private theorem rsimBip_skip : RSimBip S Lg p0 PS.skip := fun _ hk => hk

private theorem rsimBip_seq {f g : St} (hf : RSimBip S Lg p0 f) (hg : RSimBip S Lg p0 g) :
    RSimBip S Lg p0 (PS.seq f g) :=
  fun ks hk => hf _ (fun ps acc p n st buf caps body hr ha => hg ks hk ps acc p n st buf caps body hr ha)

private theorem rsimBip_reset : RSimBip S Lg p0 PS.reset := fun _ hk _ acc p n st buf caps body hr ha =>
  hk [] acc p n st buf caps body hr ha

private theorem rsimBip_rd (w : Nat) : RSimBip S Lg p0 (PS.rd w) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Lvm6.V.Acc, PS, runWBip] at ha ⊢
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | read k =>
      simp only [runWBip, if_neg hlen]
      exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runWBip_fail_not S Lg _ _ _ _ _)

private theorem rsimBip_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    RSimBip S Lg p0 (PS.draw chk upd) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Lvm6.V.Acc, PS, runWBip] at ha ⊢
  split at ha
  · rename_i hcap
    simp only [OProg.runLog] at ha
    rcases he : Lg.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with _ | e
    · rw [he] at ha; simp at ha
    · rw [he, Option.bind_some] at ha
      by_cases hc : chk (LeanVM.Protocol.Verifier.eToNat (S.chal e.2)) = true
      · rw [if_pos hc] at ha
        cases p with
        | sample k =>
          simp only [runWBip, if_pos hcap, OProg.runLog, he, Option.bind_some]
          exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runWBip_fail_not S Lg _ _ _ _ _)
      · rw [if_neg hc] at ha; exact absurd ha (runWBip_fail_not S Lg _ _ _ _ _)
  · simp [OProg.runLog] at ha

private theorem rsimBip_cap (ht w : Nat) : RSimBip S Lg p0 (PS.cap ht w) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Lvm6.V.Acc, PS, runWBip] at ha ⊢
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | commit ht' w' k =>
      by_cases hs : ht' = ht ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hs
        simp only [runWBip, if_neg hlen]
        exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
      · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha) (runWBip_fail_not S Lg _ _ _ _ _)
        simp only [replay, replay_fail, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : ht' = ht
        · exact Or.inl (Or.inr fun h2 => hs ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runWBip_fail_not S Lg _ _ _ _ _)

private theorem rsimBip_open (i : Nat) : RSimBip S Lg p0 (PS.opn i) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [Lvm6.V.Acc, PS, runWBip] at ha ⊢
  rcases hci : caps[i]? with _ | ci
  · rw [hci] at ha; simp [OProg.runLog] at ha
  · rw [hci] at ha
    simp only [OProgFacts.runLog_bind] at ha
    rcases ho : (openAllBip S .bip224 ci ps body).runLog Lg with _ | o
    · rw [ho] at ha; simp at ha
    · rw [ho, Option.bind_some] at ha
      rcases o with _ | ⟨rows, rest⟩
      · simp [OProg.runLog] at ha
      · cases p with
        | query i' ps' k =>
          by_cases hs : i' = i ∧ ps' = ps
          · obtain ⟨rfl, rfl⟩ := hs
            simp only [runWBip, hci, OProgFacts.runLog_bind, ho, Option.bind_some]
            exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
          · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha)
              (runWBip_fail_not S Lg _ _ _ _ _)
            simp only [replay, replay_fail, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases h1 : i' = i
            · exact Or.inl (Or.inr fun h2 => hs ⟨h1, h2⟩)
            · exact Or.inl (Or.inl h1)
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runWBip_fail_not S Lg _ _ _ _ _)

variable (L : List Lev)

private theorem rsimBip_rep {f : St} (hf : RSimBip S Lg p0 f) : ∀ m, RSimBip S Lg p0 (PS.rep f m)
  | 0 => rsimBip_skip S Lg p0
  | m + 1 => rsimBip_seq S Lg p0 hf (rsimBip_rep hf m)

private theorem rsimBip_posRest (ht : Nat) : ∀ cs, RSimBip S Lg p0 (PS.posRest ht cs)
  | [] => rsimBip_skip S Lg p0
  | _ :: cs => rsimBip_seq S Lg p0 (rsimBip_draw S Lg p0 _ _) (rsimBip_posRest ht cs)

private theorem rsimBip_item (it : Lvm6.V.Item) : RSimBip S Lg p0 (PS.item L it) := by
  cases it with
  | E k => exact rsimBip_rep S Lg p0 (rsimBip_rd S Lg p0 16) _
  | K k => exact rsimBip_rep S Lg p0 (rsimBip_rd S Lg p0 8) _
  | cap i => exact rsimBip_cap S Lg p0 _ _
  | G g => exact rsimBip_seq S Lg p0 (rsimBip_rd S Lg p0 8) (rsimBip_draw S Lg p0 _ _)
  | D k => exact rsimBip_rep S Lg p0 (rsimBip_draw S Lg p0 _ _) k
  | B => exact rsimBip_draw S Lg p0 _ _
  | pos i g =>
    exact rsimBip_seq S Lg p0 (rsimBip_reset S Lg p0) (rsimBip_seq S Lg p0 (rsimBip_rd S Lg p0 8)
      (rsimBip_seq S Lg p0 (rsimBip_draw S Lg p0 _ _) (rsimBip_posRest S Lg p0 _ _)))
  | «open» i => exact rsimBip_open S Lg p0 i

private theorem rsimBip_walk : ∀ s, RSimBip S Lg p0 (PS.walk L s)
  | [] => rsimBip_skip S Lg p0
  | it :: s => rsimBip_seq S Lg p0 (rsimBip_item S Lg p0 L it) (rsimBip_walk s)

private theorem kgoodBip_final : KGoodBip S Lg p0 fun _ acc => .ret (replay p0 acc.reverse) := by
  intro ps acc p n st buf caps body hr ha
  have h0 := hr []; rw [List.append_nil] at h0
  simp only [Lvm6.V.Acc, runWBip, OProg.runLog, h0, Option.some.injEq, Bool.and_eq_true] at ha ⊢
  obtain ⟨h1, h2⟩ := ha
  cases p with
  | ret b =>
    cases b
    · simp [replay] at h1
    · simp [runWBip, OProg.runLog, h2]
  | _ => simp [replay] at h1

end RSimBip

theorem replay_refinesMBip (m : List UInt8) (sh : VShape) (vk : Digest)
    (prog : List UInt8 → VerifierProgram Bool) (Lg : Log) (c : Digest) (π : Proof)
    (h : (VBip (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) (fun _ => .bip224) c π).runLog Lg = some true) :
    (VBip (schemePM m sh vk prog) (fun _ => .bip224) c π).runLog Lg = some true := by
  unfold VBip at h ⊢
  have hhdr : (schemePM m sh vk prog).hdr π =
      (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π := rfl
  rw [hhdr]
  rcases hx : (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π with _ | ⟨x, body⟩
  · rw [hx] at h; simp [OProg.runLog] at h
  · rw [hx] at h; simp only at h ⊢
    have hpre : (schemePM m sh vk prog).preOk c x =
        (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).preOk c x := rfl
    rw [hpre]
    split at h
    · rename_i hok
      rw [if_pos hok]
      simp only [OProg.runLog] at h ⊢
      rcases h0 : Lg.find? (fun e => decide (e.1 =
          Lvm.FS.toQ (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).q0)) with _ | e₀
      · rw [h0] at h; simp at h
      · rw [h0, Option.bind_some] at h
        have h0' : Lg.find? (fun e => decide (e.1 = Lvm.FS.toQ (schemePM m sh vk prog).q0)) = some e₀ := h0
        rw [h0', Option.bind_some]
        rcases h1 : Lg.find? (fun e => decide (e.1 =
            (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).seedQ e₀.2 x)) with _ | e₁
        · rw [h1] at h; simp at h
        · rw [h1, Option.bind_some] at h
          have h1' : Lg.find? (fun e => decide (e.1 = (schemePM m sh vk prog).seedQ e₀.2 x)) = some e₁ := h1
          rw [h1', Option.bind_some]
          erw [Scheme.atS_eq (schemePM m sh vk prog) rfl]
          erw [Scheme.atS_eq (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl] at h
          rw [runWBip_congr (S := schemePM m sh vk prog)
            (T := scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl rfl rfl rfl rfl rfl]
          exact rsimBip_walk (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) Lg (prog x) sh.levs
            sh.sched _ (kgoodBip_final _ Lg (prog x)) [] [] (prog x) _ _ [] [] body (fun _ => rfl) h
    · simp [OProg.runLog] at h

end Lvm.Bip
