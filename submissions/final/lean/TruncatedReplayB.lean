-- Truncated-Merkle replay bridge for Shape B (`TruncatedReplayB`):
-- 1. `climbNT` / `openNT` / `PNT` / `VS6MT` (identical to `Lvm6.V.VS6M` with `pathQuery` in `climbNT`).
-- 2. `VS6MT_eq` & `replay_refinesMT`: `VS6MT` -> `VT (scheme6VM ...) true` -> `VT (schemePM ...) true`.
-- 3. `V_schemeBU_T_eq`, `V3T_on`, `Ex3T_on`, `V3T_off`, `Ex3T_off`, `ExT_hdrB`, `ExT_ok`.
-- 4. `front_histBT`: accepting `ExT (schemeBU ...) true` history has `commits h` reading `projectedRow`.
import TruncatedFS
import Lvm6VBFin
import Lvm6XBHist

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast LeanVM.Parameters Lvm Lvm.FS Lvm.FST Lvm.Replay Lvm6.V Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest projectedRow projectedRead)

/-! ## 1. Truncated fast driver `PNT` / `VS6MT` and equality with `VT (scheme6VM ...)` -/

/-- Climb `n` levels from `d` at position `q` using `pathQuery` on each 32-byte sibling in `π`. -/
def climbNT (π : ByteArray) : Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | 0, d, _, off, k => k d off
  | n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    .query (pathQuery d (Lvm.digestAt π off) (q % 2))
      fun d' => climbNT π n d' (q / 2) (off + 32) k

/-- Open positions in order using `climbNT`. -/
def openNT (π : ByteArray) (co ht lv lb : Nat) : List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    if !Leaf.valid lb (p % 2 ^ ht) (π.extract off (off + lb)) then .ret false else
    .query (Leaf.project (π.extract off (off + lb))) fun d₀ =>
      climbNT π (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openNT π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

/-- Driver primitives with `openNT`. -/
def PNT (π : ByteArray) (L : List Lev) : Prims NStep :=
  { PN π L with
    opn := fun i ns k =>
      match ns.caps[i]? with
      | none => .ret false
      | some (co, ht, w) =>
        openNT π co ht (capOfL L ht w) (8 * min (occL L ht w) w) ns.ps ns.off fun off' os =>
          k { ns with off := off', acc := .rows i ns.ps w (occL L ht w) (8 * min (occL L ht w) w) os :: ns.acc } }

def driveNT (π : ByteArray) (L : List Lev) (s : List Item) : NStep := (PNT π L).walk L s

/-- Truncated fast verifier `VS6MT` at magic `m`. -/
def VS6MT (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) : OProg Bool :=
  if V.hdrLen sh ≤ π.size then
    if hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (V.hdrLen sh)) &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (V.hdrLen sh)) fun st =>
          driveNT π sh.levs sh.sched ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

theorem digestAt_eq_dg_drop (π : ByteArray) (off : Nat) :
    Lvm.digestAt π off = dg ((bl π).drop off) := by
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, dg, Vector.getElem_ofFn]
  rw [get!_bl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

section SimT

variable (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) (π : ByteArray)

def specAtT (ns : NS) (p : VerifierProgram Bool) : OProg Bool :=
  runWT (scheme6V sh vk dec) true ns.nr p ns.st (bl ns.buf) (capsV sh vk dec π ns.caps) ((bl π).drop ns.off)

def HkT (w : List Nat) (kN : NS → OProg Bool) (ks : Kt) : Prop :=
  ∀ ns, WOk sh vk dec w ns → kN ns = specAtT sh vk dec π ns (ks ns.ps (ns.acc.map (NV.val π)))

def SimT (wf : List Nat) (nf : NStep) (f : Lvm6.V.St) : Prop :=
  ∀ w kN ks, HkT sh vk dec π w kN ks → ∀ ns, WOk sh vk dec (wf ++ w) ns →
    nf ns kN = specAtT sh vk dec π ns (f ns.ps (ns.acc.map (NV.val π)) ks)

theorem SimT.congr {wf wf' : List Nat} {nf : NStep} {f : Lvm6.V.St} (h : wf = wf') (hs : SimT sh vk dec π wf nf f) :
    SimT sh vk dec π wf' nf f := h ▸ hs

theorem simT_skip : SimT sh vk dec π [] (PNT π sh.levs).skip V.PS.skip := fun _ _ _ hH ns hw => hH ns hw

theorem simT_seq {wf wg : List Nat} {nf ng : NStep} {f g : Lvm6.V.St} (hf : SimT sh vk dec π wf nf f)
    (hg : SimT sh vk dec π wg ng g) : SimT sh vk dec π (wf ++ wg) ((PNT π sh.levs).seq nf ng) (V.PS.seq f g) :=
  fun w kN ks hH ns hw =>
    hf (wg ++ w) (fun ns' => ng ns' kN) (fun ps acc => g ps acc ks) (fun ns' hw' => hg w kN ks hH ns' hw') ns
      (by rwa [List.append_assoc] at hw)

theorem simT_reset : SimT sh vk dec π [] (PNT π sh.levs).reset V.PS.reset := fun _ _ _ hH _ hw => hH _ hw

theorem simT_rd (w : Nat) : SimT sh vk dec π [w] ((PNT π sh.levs).rd w) (V.PS.rd w) := by
  intro wr kN ks hH ns hw
  simp only [PNT, PN, V.PS, specAtT, runWT]
  have hrw : (scheme6V sh vk dec).rw ns.nr = w := by simpa using hw 0 (by simp)
  rw [hrw, length_drop_bl]
  by_cases h : π.size - ns.off < w
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, hH]
    · simp only [specAtT, bl_append, bl_extract', List.drop_drop, List.map_cons, NV.val] <;> rfl
    · exact WOk.drop sh vk dec (a := [w]) hw rfl

theorem simT_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    SimT sh vk dec π [] ((PNT π sh.levs).draw chk upd) (V.PS.draw chk upd) := by
  intro wr kN ks hH ns hw
  simp only [PNT, PN, V.PS, specAtT, runWT]
  rw [size_bl]
  by_cases h : 32 + (bl ns.buf).length ≤ queryCap
  · rw [if_pos h, if_pos h]
    have hq : Lvm.digestBytes ns.st ++ ns.buf = toQ (ns.st.toList ++ bl ns.buf) :=
      ba_ext (by rw [bl_append, bl_digestBytes, bl_toQ])
    rw [hq]
    congr 1; funext a
    have hN : LeanVM.Protocol.Verifier.eToNat ((scheme6V sh vk dec).chal a) = Lvm.answerBits a :=
      (Lvm.VEq.answerBits_eq a).symm
    rw [hN]
    by_cases hc : chk (Lvm.answerBits a) = true
    · simp only [hc, if_true]
      rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl
    · simp only [hc]; rfl
  · rw [if_neg h, if_neg h]

theorem simT_cap (ht w : Nat) : SimT sh vk dec π [] ((PNT π sh.levs).cap ht w) (V.PS.cap ht w) := by
  intro wr kN ks hH ns hw
  simp only [PNT, PN, V.PS, specAtT, runWT]
  have hcb : (scheme6V sh vk dec).capBytes ht w = 32 * 2 ^ capOfL sh.levs ht w := rfl
  rw [hcb, length_drop_bl]
  have hp := Nat.two_pow_pos (capOfL sh.levs ht w)
  by_cases h : π.size < ns.off + 32 * 2 ^ capOfL sh.levs ht w
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), hH]
    · simp only [specAtT, bl_append, bl_extract', List.drop_drop, capsV, List.map_append, List.map_cons,
        List.map_nil, NV.val]
    · exact WOk.same sh vk dec hw rfl

theorem climbT_eq : ∀ (m : Nat) (d : Digest) (q off : Nat) (g : Option (Digest × Bytes) → OProg Bool),
    g none = .ret false →
    (climbTrunc m d q ((bl π).drop off)).bind g =
      climbNT π m d q off fun top off' => g (some (top, (bl π).drop off')) := by
  intro m
  induction m with
  | zero => intro d q off g _; rfl
  | succ m ih =>
    intro d q off g hg
    simp only [climbTrunc, climbNT]
    rw [length_drop_bl]
    by_cases h : π.size < off + 32
    · rw [if_pos (by omega), if_pos h]; exact hg
    · rw [if_neg (by omega), if_neg h]
      simp only [OProg.bind]
      rw [digestAt_eq_dg_drop π off]
      refine congrArg (OProg.query _) (funext fun d' => ?_)
      rw [List.drop_drop]
      exact ih d' (q / 2) (off + 32) g hg

theorem openAllT_eq (co ht w : Nat) :
    ∀ (ps : List Nat) (off : Nat) (g : Option (List (List K) × Bytes) → OProg Bool) (kN : Nat → List Nat → OProg Bool),
    g none = .ret false →
    (∀ off' os, kN off' os = g (some (os.map fun o => padRowOf kOfBytes w (occL sh.levs ht w)
        (((bl π).drop o).take (8 * min (occL sh.levs ht w) w)), (bl π).drop off'))) →
    (openAllT (scheme6V sh vk dec) true ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) ps ((bl π).drop off)).bind g =
      openNT π co ht (capOfL sh.levs ht w) (8 * min (occL sh.levs ht w) w) ps off kN := by
  intro ps
  induction ps with
  | nil =>
    intro off g kN _ hk
    show _ = kN off []
    rw [hk]; rfl
  | cons p ps ih =>
    intro off g kN hg hk
    simp only [openAllT, openNT]
    rw [OProg.bind_assoc]
    simp only [openOneT]
    have hlb : (scheme6V sh vk dec).lb ((scheme6V sh vk dec).capI ht w ((bl π).drop co)) =
        8 * min (occL sh.levs ht w) w := rfl
    rw [hlb, length_drop_bl]
    by_cases h : π.size - off < 8 * min (occL sh.levs ht w) w
    · rw [if_pos h, if_pos h]; exact hg
    · rw [if_neg h, if_neg h, ← extract_toQ]
      have hh : ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).ht = ht := rfl
      simp only [hh, Bool.true_and, ite_true]
      split
      · exact hg
      simp only [OProg.bind]
      refine congrArg (OProg.query _) (funext fun d₀ => ?_)
      rw [OProg.bind_assoc, List.drop_drop]
      have hci : ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).ht = ht := rfl
      have hcl : ((scheme6V sh vk dec).capI ht w ((bl π).drop co)).lv = capOfL sh.levs ht w := rfl
      rw [hcl]
      have hct : climbT true = climbTrunc := rfl
      rw [hct]
      refine (climbT_eq π _ d₀ _ _ _ hg).trans ?_
      refine congrArg (climbNT π (ht - capOfL sh.levs ht w) d₀ (p % 2 ^ ht) (off + 8 * min (occL sh.levs ht w) w))
        (funext fun top => funext fun off' => ?_)
      simp only [OProg.bind]
      by_cases hc : capHit π co ht (capOfL sh.levs ht w) p top = true
      · rw [if_pos ((capHit_iff sh vk dec π co ht w p top).mpr hc), if_pos hc]
        simp only
        rw [OProg.bind_assoc]
        refine ih off' _ _ hg ?_
        intro off'' os; rw [hk]; rfl
      · rw [if_neg (fun h' => hc ((capHit_iff sh vk dec π co ht w p top).mp h')), if_neg hc]
        exact hg

theorem simT_open (i : Nat) : SimT sh vk dec π [] ((PNT π sh.levs).opn i) (V.PS.opn i) := by
  intro wr kN ks hH ns hw
  simp only [PNT, V.PS, specAtT, runWT, capsV, List.getElem?_map]
  rcases hc : ns.caps[i]? with _ | ⟨co, ht, w⟩
  · rfl
  · simp only [Option.map_some]
    refine (openAllT_eq sh vk dec π co ht w ns.ps ns.off _ _ rfl ?_).symm
    intro off' os
    rw [hH] <;> first | rfl | exact WOk.same sh vk dec hw rfl

theorem simT_rep {wf : List Nat} {nf : NStep} {f : Lvm6.V.St} (hf : SimT sh vk dec π wf nf f) :
    ∀ m, SimT sh vk dec π (List.replicate m wf).flatten ((PNT π sh.levs).rep nf m) (V.PS.rep f m)
  | 0 => simT_skip sh vk dec π
  | m + 1 => simT_seq sh vk dec π hf (simT_rep hf m)

theorem simT_posRest (ht : Nat) :
    ∀ cs, SimT sh vk dec π [] ((PNT π sh.levs).posRest ht cs) (V.PS.posRest ht cs)
  | [] => simT_skip sh vk dec π
  | _ :: cs => simT_seq sh vk dec π (simT_draw sh vk dec π _ _) (simT_posRest ht cs)

theorem simT_item (it : Item) :
    SimT sh vk dec π (widthsI it) ((PNT π sh.levs).item sh.levs it) (V.PS.item sh.levs it) := by
  cases it with
  | E k => exact simT_rep sh vk dec π (simT_rd sh vk dec π 16) _
  | K k => exact simT_rep sh vk dec π (simT_rd sh vk dec π 8) _
  | cap i => exact simT_cap sh vk dec π _ _
  | G g => exact simT_seq sh vk dec π (simT_rd sh vk dec π 8) (simT_draw sh vk dec π _ _)
  | D k => exact SimT.congr sh vk dec π (by simp [widthsI]) (simT_rep sh vk dec π (simT_draw sh vk dec π _ _) k)
  | B => exact simT_draw sh vk dec π _ _
  | pos i g =>
    exact simT_seq sh vk dec π (simT_reset sh vk dec π) (simT_seq sh vk dec π (simT_rd sh vk dec π 8)
      (simT_seq sh vk dec π (simT_draw sh vk dec π _ _) (simT_posRest sh vk dec π _ _)))
  | «open» i => exact simT_open sh vk dec π i

theorem simT_walk : ∀ s, SimT sh vk dec π (widths s) (driveNT π sh.levs s) (V.PS.walk sh.levs s)
  | [] => simT_skip sh vk dec π
  | it :: s => simT_seq sh vk dec π (simT_item sh vk dec π it) (simT_walk s)

end SimT

theorem runWT_congr {S T : Scheme} (trunc : Bool) (hrw : S.rw = T.rw) (hE : S.decE = T.decE) (hc : S.chal = T.chal)
    (hcap : S.capOf = T.capOf) (hocc : S.occ = T.occ) (hK : S.decK = T.decK) :
    ∀ (p : VerifierProgram Bool) (n : Nat) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes),
      runWT S trunc n p st buf caps body = runWT T trunc n p st buf caps body := by
  have hcb : S.capBytes = T.capBytes := by funext ht w; simp only [Scheme.capBytes, hcap]
  have hci : S.capI = T.capI := by funext ht w b; simp only [Scheme.capI, Scheme.capBytes, hcap]
  have hoa' : ∀ ci ps body, openAllT S trunc ci ps body = openAllT T trunc ci ps body := by
    intro ci ps
    induction ps with
    | nil => intro; rfl
    | cons p ps ih =>
      intro body
      simp only [openAllT, openOneT, Scheme.lb, Scheme.padRow, hocc, hK, ih]
      rfl
  have hoa : openAllT S trunc = openAllT T trunc := by funext ci ps body; exact hoa' ci ps body
  intro p
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body; simp only [runWT, hrw, hE]; split_ifs
    · rfl
    · exact ih _ _ _ _ _ _
  | sample k ih =>
    intro n st buf caps body; simp only [runWT, hc]; split_ifs
    · exact congrArg (OProg.query _) (funext fun a => ih _ _ _ _ _ _)
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body; simp only [runWT, hcb, hci]; split_ifs
    · rfl
    · exact ih _ _ _ _ _
  | query i ps k ih =>
    intro n st buf caps body; simp only [runWT, hoa]
    cases caps[i]? with
    | none => rfl
    | some ci =>
      simp only; congr 1; funext o
      rcases o with _ | ⟨rows, rest⟩
      · rfl
      · exact ih rows _ _ _ _ _

theorem VS6MT_eq (m : List UInt8) (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool)
    (F : ByteArray → List NV → Bool)
    (hF : ∀ π acc, F π acc = dec ((bl π).take (V.hdrLen sh)) (acc.map (NV.val π))) (c : Digest) (π : Proof) :
    VS6MT m sh F vk c π = VT (scheme6VM m sh vk dec) (fun _ => true) c π := by
  unfold VS6MT VT
  rw [show (scheme6VM m sh vk dec).hdr π = hdr6 sh π from rfl]
  unfold hdr6
  by_cases h : V.hdrLen sh ≤ π.size
  · rw [if_pos h, if_pos h]
    dsimp only
    have hx : π.extract 0 (V.hdrLen sh) = ⟨((bl π).take (V.hdrLen sh)).toArray⟩ :=
      ba_ext (by rw [bl_extract, List.drop_zero, Nat.sub_zero]; rfl)
    have hlen : ((bl π).take (V.hdrLen sh)).length = V.hdrLen sh := by rw [List.length_take, ← size_bl]; omega
    have hpre : (scheme6VM m sh vk dec).preOk c (π.data.toList.take (V.hdrLen sh)) =
        (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (V.hdrLen sh)) &&
          decide (32 + V.hdrLen sh ≤ queryCap)) := by
      show (hdrOkWithM m leafStmt nodeStmt sh.nStar vk c ⟨((bl π).take (V.hdrLen sh)).toArray⟩ &&
          decide (32 + (enc6 ((bl π).take (V.hdrLen sh))).length ≤ queryCap)) = _
      rw [show (enc6 ((bl π).take (V.hdrLen sh))).length = V.hdrLen sh from hlen, leafStmtF_eq, nodeStmtF_eq, hx]
    rw [hpre]
    by_cases hok : (hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (V.hdrLen sh)) &&
        decide (32 + V.hdrLen sh ≤ queryCap)) = true
    · rw [if_pos hok, if_pos hok]
      refine congrArg (OProg.query q0Q) (funext fun a₀ => ?_)
      have hseed : Lvm.digestBytes a₀ ++ π.extract 0 (V.hdrLen sh) =
          (scheme6VM m sh vk dec).seedQ a₀ (π.data.toList.take (V.hdrLen sh)) := by
        apply ba_ext; rw [bl_append, bl_digestBytes, hx]; rfl
      rw [hseed]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      erw [Scheme.atS_eq (scheme6VM m sh vk dec) rfl]
      rw [runWT_congr (S := scheme6VM m sh vk dec) (T := scheme6V sh vk dec) true rfl rfl rfl rfl rfl rfl]
      refine simT_walk sh vk dec π sh.sched [] (fun ns => .ret (F π ns.acc && decide (π.size ≤ ns.off)))
        (fun _ acc => .ret (dec ((bl π).take (V.hdrLen sh)) acc)) ?_ ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ ?_
      rotate_left
      · intro j hj
        simp only [List.append_nil] at hj ⊢
        show (widths sh.sched).getD (0 + j) 8 = _
        rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]
      intro ns _
      show OProg.ret (F π ns.acc && decide (π.size ≤ ns.off)) =
        OProg.ret (dec ((bl π).take (V.hdrLen sh)) (ns.acc.map (NV.val π)) && ((bl π).drop ns.off).isEmpty)
      rw [hF, isEmpty_drop_bl]
    · rw [if_neg hok, if_neg hok]
  · rw [if_neg h, if_neg h]

/-! ## 2. Replay refinement `replay_refinesMT` for `runWT S true` -/

section RSimT

variable (S : Scheme) (Lg : Log) (p0 : VerifierProgram Bool)

def KGoodT (ks : Kt) : Prop :=
  ∀ ps acc p n st buf caps body, Res p0 p acc → V.Acc Lg (runWT S true n (ks ps acc) st buf caps body) →
    V.Acc Lg (runWT S true n p st buf caps body)

def RSimT (f : Lvm6.V.St) : Prop :=
  ∀ ks, KGoodT S Lg p0 ks → ∀ ps acc p n st buf caps body, Res p0 p acc →
    V.Acc Lg (runWT S true n (f ps acc ks) st buf caps body) → V.Acc Lg (runWT S true n p st buf caps body)

theorem rsimT_skip : RSimT S Lg p0 V.PS.skip := fun _ hk => hk

theorem rsimT_seq {f g : Lvm6.V.St} (hf : RSimT S Lg p0 f) (hg : RSimT S Lg p0 g) : RSimT S Lg p0 (V.PS.seq f g) :=
  fun ks hk => hf _ (fun ps acc p n st buf caps body hr ha => hg ks hk ps acc p n st buf caps body hr ha)

theorem rsimT_reset : RSimT S Lg p0 V.PS.reset := fun _ hk _ acc p n st buf caps body hr ha =>
  hk [] acc p n st buf caps body hr ha

theorem runWT_fail_not (n : Nat) (st : Digest) (buf : Bytes) (caps : List CapI) (body : Bytes) :
    ¬ V.Acc Lg (runWT S true n .fail st buf caps body) := by
  simp [V.Acc, runWT, OProg.runLog]

theorem rsimT_rd (w : Nat) : RSimT S Lg p0 (V.PS.rd w) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [V.Acc] at ha ⊢; simp only [V.PS, runWT] at ha
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | read k =>
      simp only [runWT, if_neg hlen]
      exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runWT_fail_not S Lg _ _ _ _ _)

theorem rsimT_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) : RSimT S Lg p0 (V.PS.draw chk upd) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [V.Acc] at ha ⊢; simp only [V.PS, runWT] at ha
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
          simp only [runWT, if_pos hcap, OProg.runLog, he, Option.bind_some]
          exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => rfl) ha
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runWT_fail_not S Lg _ _ _ _ _)
      · rw [if_neg hc] at ha; exact absurd ha (runWT_fail_not S Lg _ _ _ _ _)
  · simp [OProg.runLog] at ha

theorem rsimT_cap (ht w : Nat) : RSimT S Lg p0 (V.PS.cap ht w) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [V.Acc] at ha ⊢; simp only [V.PS, runWT] at ha
  split at ha
  · simp [OProg.runLog] at ha
  · rename_i hlen
    cases p with
    | commit ht' w' k =>
      by_cases hs : ht' = ht ∧ w' = w
      · obtain ⟨rfl, rfl⟩ := hs
        simp only [runWT, if_neg hlen]
        exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
      · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha) (runWT_fail_not S Lg _ _ _ _ _)
        simp only [replay, replay_fail, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : ht' = ht
        · exact Or.inl (Or.inr fun h2 => hs ⟨h1, h2⟩)
        · exact Or.inl (Or.inl h1)
    | _ =>
      exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
        (runWT_fail_not S Lg _ _ _ _ _)

theorem rsimT_open (i : Nat) : RSimT S Lg p0 (V.PS.opn i) := by
  intro ks hk ps acc p n st buf caps body hr ha
  simp only [V.Acc] at ha ⊢; simp only [V.PS, runWT] at ha
  rcases hci : caps[i]? with _ | ci
  · rw [hci] at ha; simp [OProg.runLog] at ha
  · rw [hci] at ha
    simp only [OProgFacts.runLog_bind] at ha
    rcases ho : (openAllT S true ci ps body).runLog Lg with _ | o
    · rw [ho] at ha; simp at ha
    · rw [ho, Option.bind_some] at ha
      rcases o with _ | ⟨rows, rest⟩
      · simp [OProg.runLog] at ha
      · cases p with
        | query i' ps' k =>
          by_cases hs : i' = i ∧ ps' = ps
          · obtain ⟨rfl, rfl⟩ := hs
            simp only [runWT, hci, OProgFacts.runLog_bind, ho, Option.bind_some]
            exact hk _ _ _ _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha
          · refine absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => ?_) ha)
              (runWT_fail_not S Lg _ _ _ _ _)
            simp only [replay, replay_fail, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases h1 : i' = i
            · exact Or.inl (Or.inr fun h2 => hs ⟨h1, h2⟩)
            · exact Or.inl (Or.inl h1)
        | _ =>
          exact absurd (hk _ _ .fail _ _ _ _ _ (res_cons p0 hr _ _ fun _ => by simp [replay]) ha)
            (runWT_fail_not S Lg _ _ _ _ _)

variable (L : List Lev)

theorem rsimT_rep {f : Lvm6.V.St} (hf : RSimT S Lg p0 f) : ∀ m, RSimT S Lg p0 (V.PS.rep f m)
  | 0 => rsimT_skip S Lg p0
  | m + 1 => rsimT_seq S Lg p0 hf (rsimT_rep hf m)

theorem rsimT_posRest (ht : Nat) : ∀ cs, RSimT S Lg p0 (V.PS.posRest ht cs)
  | [] => rsimT_skip S Lg p0
  | _ :: cs => rsimT_seq S Lg p0 (rsimT_draw S Lg p0 _ _) (rsimT_posRest ht cs)

theorem rsimT_item (it : Item) : RSimT S Lg p0 (V.PS.item L it) := by
  cases it with
  | E k => exact rsimT_rep S Lg p0 (rsimT_rd S Lg p0 16) _
  | K k => exact rsimT_rep S Lg p0 (rsimT_rd S Lg p0 8) _
  | cap i => exact rsimT_cap S Lg p0 _ _
  | G g => exact rsimT_seq S Lg p0 (rsimT_rd S Lg p0 8) (rsimT_draw S Lg p0 _ _)
  | D k => exact rsimT_rep S Lg p0 (rsimT_draw S Lg p0 _ _) k
  | B => exact rsimT_draw S Lg p0 _ _
  | pos i g =>
    exact rsimT_seq S Lg p0 (rsimT_reset S Lg p0) (rsimT_seq S Lg p0 (rsimT_rd S Lg p0 8)
      (rsimT_seq S Lg p0 (rsimT_draw S Lg p0 _ _) (rsimT_posRest S Lg p0 _ _)))
  | «open» i => exact rsimT_open S Lg p0 i

theorem rsimT_walk : ∀ s, RSimT S Lg p0 (V.PS.walk L s)
  | [] => rsimT_skip S Lg p0
  | it :: s => rsimT_seq S Lg p0 (rsimT_item S Lg p0 L it) (rsimT_walk s)

theorem kgoodT_final : KGoodT S Lg p0 fun _ acc => .ret (replay p0 acc.reverse) := by
  intro ps acc p n st buf caps body hr ha
  have h0 := hr []
  rw [List.append_nil] at h0
  simp only [V.Acc, runWT, OProg.runLog, h0, Option.some.injEq, Bool.and_eq_true] at ha ⊢
  obtain ⟨h1, h2⟩ := ha
  cases p with
  | ret b => cases b <;> [simp [replay] at h1; simp [runWT, OProg.runLog, h2]]
  | _ => simp [replay] at h1

end RSimT

theorem replay_refinesMT (m : List UInt8) (sh : VShape) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool)
    (Lg : Log) (c : Digest) (π : Proof)
    (h : (VT (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) (fun _ => true) c π).runLog Lg = some true) :
    (VT (schemePM m sh vk prog) (fun _ => true) c π).runLog Lg = some true := by
  rw [runLog_VT] at h ⊢
  have hhdr : (schemePM m sh vk prog).hdr π =
      (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π := rfl
  rw [hhdr]
  rcases hx : (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).hdr π with _ | ⟨x, body⟩
  · rw [hx] at h; simp at h
  · rw [hx] at h; simp only at h ⊢
    have hpre : (schemePM m sh vk prog).preOk c x =
        (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).preOk c x := rfl
    rw [hpre]
    split at h
    · rename_i hok
      rw [if_pos hok]
      rcases h0 : Lg.find? (fun e => decide (e.1 = toQ (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).q0)) with _ | e₀
      · rw [h0] at h; simp at h
      · rw [h0, Option.bind_some] at h
        have h0' : Lg.find? (fun e => decide (e.1 = toQ (schemePM m sh vk prog).q0)) = some e₀ := h0
        rw [h0', Option.bind_some]
        rcases h1 : Lg.find? (fun e => decide (e.1 = (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)).seedQ e₀.2 x)) with _ | e₁
        · rw [h1] at h; simp at h
        · rw [h1, Option.bind_some] at h
          have h1' : Lg.find? (fun e => decide (e.1 = (schemePM m sh vk prog).seedQ e₀.2 x)) = some e₁ := h1
          rw [h1', Option.bind_some]
          erw [Scheme.atS_eq (schemePM m sh vk prog) rfl]
          erw [Scheme.atS_eq (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) rfl] at h
          rw [← runLog_runWT] at h ⊢
          rw [runWT_congr (S := schemePM m sh vk prog)
            (T := scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) true rfl rfl rfl rfl rfl rfl]
          exact rsimT_walk (scheme6VM m sh vk (fun x acc => replay (prog x) acc.reverse)) Lg (prog x) sh.levs
            sh.sched _ (kgoodT_final _ Lg (prog x)) [] [] (prog x) _ _ [] [] body (fun _ => rfl) h
    · simp at h

/-! ## 3. Scheme equivalence (`schemeBU` / `scheme3` / `schemePM`) under `VT` and `ExT` -/

theorem V_schemeBU_T_gen (Φ : Phases) (vk : Digest) (prog : List UInt8 → VerifierProgram Bool)
    (ok' : Digest → List UInt8 → Bool) (c : Digest) (π : Proof)
    (hok : ∀ x body, V.hdr6 (toV P17) π = some (x, body) →
      ok' c x = V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩) :
    VT (schemeBU Φ vk prog ok') (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB P17B) vk prog) (fun _ => true) c π := by
  unfold VT
  have hh : (schemeBU Φ vk prog ok').hdr π = V.hdr6 (toV P17) π := rfl
  have hh' : (schemePM Cert.magicB (toVB P17B) vk prog).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh, hh']
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hpre : (schemeBU Φ vk prog ok').preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk prog).preOk c x := by
      show (ok' c x && _) = (V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩ && _)
      rw [hok x body e]; rfl
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      erw [Scheme.atS_eq (schemePM Cert.magicB (toVB P17B) vk prog) rfl]
      have hrw : ((schemeBU Φ vk prog ok').atS x).rw =
          (schemePM Cert.magicB (toVB P17B) vk prog).rw := by
        funext n
        show max 1 (V.rwOf (sched6B P17B) n) = V.rwOf (sched6B P17B) n
        exact Nat.max_eq_right (V.rwOf_pos _ n)
      exact runWT_congr true hrw rfl rfl rfl rfl rfl (prog x) 0 st [] [] body
    · rfl

theorem V_schemeBU_T_eq (Φ : Phases) (vk : Digest) (hcap : PhBTab.capInB = true) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    VT (schemeBU Φ vk Lvm6.VB.P₂ (Lvm6.VB.ok₂ vk)) (fun _ => true) c π =
      VT (schemePM Cert.magicB (toVB P17B) vk Lvm6.VB.P₂) (fun _ => true) c π := by
  refine V_schemeBU_T_gen Φ vk Lvm6.VB.P₂ (Lvm6.VB.ok₂ vk) c π fun x body e => ?_
  have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [Lvm6.Cert.hdr6_some e, Lvm6.VB.u64At_take]
  unfold Lvm6.VB.ok₂
  rw [hcap, hb', hb, Bool.true_and, Bool.true_and]

theorem openAllT_agreeOn {S T : Scheme} (trunc : Bool) (ci : CapI)
    (hocc : S.occ ci.ht ci.wd = T.occ ci.ht ci.wd) (hdecK : S.decK = T.decK) :
    ∀ (ps : List Nat) (body : Bytes), openAllT S trunc ci ps body = openAllT T trunc ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAllT, openOneT, Scheme.lb, Scheme.padRow, hocc, hdecK]
    congr 1; funext o; rcases o with _ | ⟨r, rest⟩
    · rfl
    · dsimp only; rw [openAllT_agreeOn trunc ci hocc hdecK ps rest]

theorem runWT_agreeOn {S T : Scheme} {K : Nat → Nat → Prop} (hA : Scheme.AgreeOn S T K) (trunc : Bool) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p →
      ∀ n st buf caps body,
        (∀ ci ∈ caps, S.occ ci.ht ci.wd = T.occ ci.ht ci.wd) →
        runWT S trunc n p st buf caps body = runWT T trunc n p st buf caps body := by
  intro p hC
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro n st buf caps body hcaps
    simp only [runWT, hA.rw, hA.decE]; split_ifs
    · rfl
    · exact ih _ (hC _) _ _ _ _ _ hcaps
  | sample k ih =>
    intro n st buf caps body hcaps
    simp only [runWT, hA.chal]; split_ifs
    · exact congrArg (OProg.query _) (funext fun a => ih _ (hC _) _ _ _ _ _ hcaps)
    · rfl
  | commit ht w k ih =>
    intro n st buf caps body hcaps
    obtain ⟨hK, hC'⟩ := hC
    have hcb : S.capBytes ht w = T.capBytes ht w := by simp only [Scheme.capBytes, hA.cap ht w hK]
    have hci : S.capI ht w body = T.capI ht w body := by simp only [Scheme.capI, Scheme.capBytes, hA.cap ht w hK]
    simp only [runWT, hcb, hci]; split_ifs
    · rfl
    · refine ih hC' _ _ _ _ _ fun ci hmem => ?_
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hcaps ci h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hA.occ ht w hK
  | query i ps k ih =>
    intro n st buf caps body hcaps
    simp only [runWT]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hocc : S.occ ci.ht ci.wd = T.occ ci.ht ci.wd := hcaps ci (List.mem_of_getElem? hci)
      dsimp only
      rw [openAllT_agreeOn trunc ci hocc hA.decK ps body]
      congr 1; funext o; rcases o with _ | ⟨rows, rest⟩
      · rfl
      · exact ih rows (hC rows) _ _ _ _ _ hcaps

theorem trunT_agreeOn {S T : Scheme} {K : Nat → Nat → Prop} (hA : Scheme.AgreeOn S T K) (trunc : Bool) (L : Log) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p →
      ∀ st buf caps body h,
        (∀ ci ∈ caps, S.occ ci.ht ci.wd = T.occ ci.ht ci.wd) →
        trunT S trunc L p st buf caps body h = trunT T trunc L p st buf caps body h := by
  intro p hC
  induction p with
  | ret b => intros; rfl
  | fail => intros; rfl
  | grind _ _ _ => intros; rfl
  | read k ih =>
    intro st buf caps body h hcaps
    simp only [trunT, hA.rw, hA.decE]; split_ifs
    · rfl
    · exact ih _ (hC _) _ _ _ _ _ hcaps
  | sample k ih =>
    intro st buf caps body h hcaps
    simp only [trunT, hA.chal]; split_ifs
    · cases L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rfl
      | some e => exact ih _ (hC _) _ _ _ _ _ hcaps
    · rfl
  | commit ht w k ih =>
    intro st buf caps body h hcaps
    obtain ⟨hK, hC'⟩ := hC
    have hcb : S.capBytes ht w = T.capBytes ht w := by simp only [Scheme.capBytes, hA.cap ht w hK]
    have hci : S.capI ht w body = T.capI ht w body := by simp only [Scheme.capI, Scheme.capBytes, hA.cap ht w hK]
    have hw : wordOfT S trunc L (T.capI ht w body) = wordOfT T trunc L (T.capI ht w body) := by
      cases trunc <;> funext p <;>
        simp [wordOfT, wordOfTrunc, Scheme.wordOf, Scheme.padRow, Scheme.lb, Scheme.capI, hA.occ ht w hK, hA.decK]
    simp only [trunT, hcb, hci, hw]; split_ifs
    · rfl
    · refine ih hC' _ _ _ _ _ fun ci hmem => ?_
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hcaps ci h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hA.occ ht w hK
  | query i ps k ih =>
    intro st buf caps body h hcaps
    simp only [trunT]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hocc : S.occ ci.ht ci.wd = T.occ ci.ht ci.wd := hcaps ci (List.mem_of_getElem? hci)
      dsimp only
      rw [openAllT_agreeOn trunc ci hocc hA.decK ps body]
      cases (openAllT T trunc ci ps body).runLog L with
      | none => rfl
      | some o => rcases o with _ | ⟨rows, rest⟩ <;> [rfl; exact ih rows (hC rows) _ _ _ _ _ hcaps]

theorem V3T_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VT (scheme3 Φ vk P₂ ok₂) isBH c π = VT (schemeBU Φ vk P₂ ok₂) (fun _ => true) c π := by
  unfold VT
  have hh3 : (scheme3 Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  rw [hh3, hhB]
  rcases e : (schemeU1 Φ vk).hdr π with _ | ⟨x, body⟩
  · rfl
  · obtain ⟨hxb, K, hC, hA⟩ := agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    dsimp only
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWT_agreeOn hA true (P₂ x) hC 0 st [] [] body (by simp)
    · rfl

theorem Ex3T_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    ExT (scheme3 Φ vk P₂ ok₂) isBH ext c π L = ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) ext c π L := by
  unfold ExT
  have hh3 : (scheme3 Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = (schemeU1 Φ vk).hdr π := rfl
  rw [hh3, hhB]
  rcases e : (schemeU1 Φ vk).hdr π with _ | ⟨x, body⟩
  · rfl
  · obtain ⟨hxb, K, hC, hA⟩ := agreeOn Φ vk P₂ ok₂ hFB π hb x body e
    dsimp only
    have hP : (scheme3 Φ vk P₂ ok₂).P x = P₂ x := by show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      have htr := trunT_agreeOn hA true L (P₂ x) hC e₁.2 [] [] body [] (by simp)
      change (trunT ((scheme3 Φ vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _ =
        (trunT ((schemeBU Φ vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _
      rw [htr]
    · rfl

theorem V3T_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    VT (scheme3 Φ vk P₂ ok₂) isBH c π = (schemeU Φ vk).V c π := by
  rw [VT_eq_V_of_false (S := scheme3 Φ vk P₂ ok₂) isBH fun x body e => (agreeOff Φ hF17 vk P₂ ok₂ π hb hf x body e).1]
  exact V3_off Φ hF17 vk P₂ ok₂ c π hb hf

theorem Ex3T_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) (hf : V.isF π = false) :
    ExT (scheme3 Φ vk P₂ ok₂) isBH ext c π L = (schemeU Φ vk).Ex ext c π L := by
  rw [ExT_eq_Ex_of_false (S := scheme3 Φ vk P₂ ok₂) isBH ext fun x body e => (agreeOff Φ hF17 vk P₂ ok₂ π hb hf x body e).1]
  exact Ex3_off Φ hF17 vk P₂ ok₂ ext c π L hb hf

theorem ExT_hdrB {Φ : Phases} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
    {ok₂ : Digest → List UInt8 → Bool} {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold ExT at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    dsimp only at hE
    split at hE
    · obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨⟨b, _⟩, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      split at hE
      · exact ⟨(Prod.mk.inj (Option.some.inj hE)).1.symm, hs⟩
      · cases hE
    · cases hE
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem ExT_ok {S : Scheme} {isTrunc : S.Stmt → Bool} {c : Digest} {π : Proof} {L : Log}
    {x : S.Stmt} {h : List Ev} (hE : ExT S isTrunc (fun _ x h => (x, h)) c π L = some (x, h)) :
    S.ok c x = true := by
  unfold ExT at hE
  cases hh : S.hdr π with
  | none => rw [hh] at hE; cases hE
  | some xb =>
    obtain ⟨x', body⟩ := xb
    rw [hh] at hE; dsimp only at hE
    split at hE
    · rename_i hpre
      obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨_, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨⟨b, _⟩, _, hE⟩ := Option.bind_eq_some_iff.mp hE
      split at hE
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hE)
        unfold Scheme.preOk at hpre; simp at hpre; exact hpre.1
      · cases hE
    · cases hE

/-! ## 4. Truncated `front_histBT`: commits read `projectedRow` -/

open Lvm.X (fmAns xRowOf decLE zeroDL)
open Lvm6.X hiding lvB
open Lvm6.XB

theorem climbTrunc_rest (L : Log) : ∀ n d q body top rest,
    (climbTrunc n d q body).runLog L = some (some (top, rest)) → rest = body.drop (32 * n)
  | 0, _, _, _, _, _, h => by simp [climbTrunc, OProg.runLog] at h; exact h.2.symm
  | n + 1, d, q, body, top, rest, h => by
    rw [climbTrunc] at h
    split at h
    · simp [OProg.runLog] at h
    · simp only [OProg.runLog, Option.bind_eq_some_iff] at h
      obtain ⟨e, _, hcl⟩ := h
      rw [climbTrunc_rest L n e.2 (q / 2) (body.drop 32) top rest hcl, List.drop_drop]
      congr 1; omega

theorem openOneT_true_rest (S : Scheme) (L : Log) (ci : CapI) (p : Nat) (body rest : Bytes) (row : List K)
    (h : (openOneT S true ci p body).runLog L = some (some (row, rest))) :
    rest = body.drop (S.lb ci + 32 * (ci.ht - ci.lv)) := by
  rw [openOneT] at h
  split at h
  · simp [OProg.runLog] at h
  · split at h
    · simp [OProg.runLog] at h
    simp only [OProg.runLog, Option.bind_eq_some_iff] at h
    obtain ⟨e, _, hrest⟩ := h
    rw [OProgFacts.runLog_bind, Option.bind_eq_some_iff] at hrest
    obtain ⟨r, hcl, hfin⟩ := hrest
    rcases r with _ | ⟨top, rest'⟩
    · simp [OProg.runLog] at hfin
    · simp only [OProg.runLog] at hfin
      split at hfin
      · cases hfin
        have hct : climbT true = climbTrunc := rfl
        rw [hct] at hcl
        rw [climbTrunc_rest L _ e.2 _ _ top rest hcl, List.drop_drop]
      · simp at hfin

theorem openAllT_true_rest (S : Scheme) (L : Log) (ci : CapI) :
    ∀ ps body rest rows, (openAllT S true ci ps body).runLog L = some (some (rows, rest)) →
      rest = body.drop (ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)))
  | [], body, rest, _, h => by simp [openAllT, OProg.runLog] at h; simp [h.2]
  | p :: ps, body, rest, rows, h => by
    simp only [openAllT, OProgFacts.runLog_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    rcases r1 with _ | ⟨row, rest1⟩
    · simp [OProg.runLog] at h2
    · rw [OProgFacts.runLog_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨r2, h2', h3⟩ := h2
      rcases r2 with _ | ⟨rs, rest2⟩
      · simp [OProg.runLog] at h3
      · simp [OProg.runLog] at h3
        obtain ⟨_, rfl⟩ := h3
        rw [openAllT_true_rest S L ci ps rest1 rest2 rs h2', openOneT_true_rest S L ci p body rest1 row h1,
          List.drop_drop]
        congr 1; simp [Nat.succ_mul]; omega

def capEntT (S : Scheme) (L : Log) (π : Proof) (e : Nat × Nat × Nat) : Nat × Nat × LeanVM.Protocol.Compile.Word :=
  (e.1, e.2.1, wordOfTrunc S L (S.capI e.1 e.2.1 (π.data.toList.drop e.2.2)))

theorem trunT_frontB (S : Scheme) (hc : ∀ a, S.chal a = Lvm.FS.chalOf a) (π : Proof) (L : Log) (t : Nat → Nat) :
    ∀ (p : VerifierProgram Bool) (os : List Op) (ws : List Nat) (P o b : Nat) (st : Digest) (buf : List UInt8)
      (caps : List CapI) (body : List UInt8) (h h' : List Ev),
    Follows p os → QLen t p → (∀ k, S.rw (Lvm.FS.nReads h + k) = ws.getD k 8) →
    RSB π L P o b st buf body h → P ≤ msgsB.length →
    msgsB.drop P = msgsOp S.capOf S.occ t (caps.map shp) ws o b os →
    contigOp S.capOf (caps.map shp) ws b os = true →
    trunT S true L p st buf caps body h = some (true, h') →
    ChainHistB π L h' ∧
      commits h' = commits h ++ (capsOp S.capOf S.occ t (caps.map shp) ws o os).map (capEntT S L π) ∧
      ∃ evs, h' = h ++ evs ∧ List.Forall₂ (EvSrcB S π L) (srcsOp S.capOf S.occ t (caps.map shp) ws o P os) evs := by
  intro p
  induction p with
  | ret r =>
    intro os ws P o b st buf caps body h h' hF _ _ hR hP _ _ hT
    have hos : os = [] := hF; subst hos
    simp only [trunT, Option.some.injEq, Prod.mk.injEq] at hT
    obtain ⟨_, rfl⟩ := hT
    refine ⟨fun j hj => ?_, by simp [capsOp], [], by simp, by simp [srcsOp]⟩
    obtain ⟨a, ha1, ha2⟩ := hR.hist j hj
    have := hR.len
    exact ⟨a, ha1, ha2, by simp only [nChB]; omega⟩
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT; simp [trunT] at hT
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ hF; exact hF.elim
  | read k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .rd := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · simp at hT
      · have h0 : S.rw (Lvm.FS.nReads h) = ws.getD 0 8 := by simpa using hw 0
        rw [h0] at hT
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) + j) =
            ws.tail.getD j 8 := by
          intro j; rw [Len.getD_tail, ← hw (j + 1), Lvm6.X.nReads_read, Nat.add_assoc, Nat.add_comm 1 j]
        have hR' := hR.absorb (ws.getD 0 8) (h ++ [Ev.read (S.decE (body.take (ws.getD 0 8)))]) (samples_read _ _)
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws.tail P _ _ st _ caps _ _ h' (h2 _) (hQ _) hw' hR' hP
          (by rw [hm]; rfl) (by rw [← hct]; rfl) hT
        refine ⟨e1, ?_, Ev.read (S.decE (body.take (ws.getD 0 8))) :: evs, by rw [e3, List.append_assoc]; rfl,
          List.Forall₂.cons ?_ e4⟩
        · rw [e2, commits_snoc]; simp [commits, capsOp]
        · show _ = _; rw [hR.body]
  | sample k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .smp := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · obtain ⟨e, hf, hT'⟩ := Option.bind_eq_some_iff.mp hT
        rw [msgsOp] at hm
        obtain ⟨hm1, hm2⟩ := msgs_consB hm
        have hPl : P < msgsB.length := by
          by_contra hc'; rw [List.drop_eq_nil_of_le (by omega)] at hm; exact List.cons_ne_nil _ _ hm.symm
        have hfm : fmAns (fsQB π) zeroDL L (P + 1) = some e.2 := by
          simp only [fmAns, hR.fm, Option.bind_some]; rw [fsQB_msg hm1, ← hR.buf, hf]; rfl
        have hR' : RSB π L (P + 1) o 0 e.2 [] body (h ++ [Ev.sample (S.chal e.2)]) := by
          refine ⟨hR.body, by simp, Nat.zero_le _, hfm, ?_, ?_⟩
          · rw [samples_sample, List.length_append, List.length_singleton, hR.len]
          · intro j hj
            rw [samples_sample, List.length_append, List.length_singleton] at hj
            by_cases hjl : j < (samples h).length
            · obtain ⟨a, ha1, ha2⟩ := hR.hist j hjl
              exact ⟨a, ha1, by simp only [samples_sample, List.getElem_append_left hjl, ha2]⟩
            · have hj' : j = (samples h).length := by omega
              subst hj'
              refine ⟨e.2, by rw [show (samples h).length + 2 = P + 1 by have := hR.len; omega]; exact hfm, ?_⟩
              simp [samples_sample, hc]
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.sample (S.chal e.2)]) + j) = ws.getD j 8 := by
          intro j; rw [Lvm6.X.nReads_sample]; exact hw j
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih _ os ws (P + 1) o 0 e.2 [] caps body _ h' (h2 _) (hQ _) hw' hR'
          (by omega) hm2 (by rw [← hct]; rfl) hT'
        refine ⟨e1, ?_, Ev.sample (S.chal e.2) :: evs, by rw [e3, List.append_assoc]; rfl,
          List.Forall₂.cons ⟨e.2, hfm, hc _⟩ e4⟩
        rw [e2, commits_snoc]; simp [commits, capsOp]
      · simp at hT
  | commit ht w k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .cap ht w := by simpa using h1
      subst ho
      simp only [trunT] at hT
      split at hT
      · simp at hT
      · have hcb : S.capBytes ht w = 32 * 2 ^ S.capOf ht w := rfl
        rw [hcb] at hT
        have hR' := hR.absorb (32 * 2 ^ S.capOf ht w)
          (h ++ [Ev.commit ht w (wordOfTrunc S L (S.capI ht w body))]) (samples_commit _ _ _ _)
        have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.commit ht w (wordOfTrunc S L (S.capI ht w body))]) + j) =
            ws.getD j 8 := by
          intro j; rw [Lvm6.X.nReads_commit]; exact hw j
        have hs : (caps ++ [S.capI ht w body]).map shp = caps.map shp ++ [(ht, w, S.capOf ht w)] := by
          rw [List.map_append]; rfl
        obtain ⟨e1, e2, evs, e3, e4⟩ := ih os ws P _ _ st _ _ _ _ h' h2 hQ hw' hR' hP
          (by rw [hm, hs]; rfl) (by rw [← hct, hs]; rfl) hT
        rw [hs] at e4
        refine ⟨e1, ?_, Ev.commit ht w (wordOfTrunc S L (S.capI ht w body)) :: evs,
          by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
        rw [e2, commits_snoc, hs, hR.body]
        simp [commits, capsOp, capEntT]
  | query i ps k ih =>
    intro os ws P o b st buf caps body h h' hF hQ hw hR hP hm hct hT
    obtain ⟨h1, h2⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o' os =>
      have ho : o' = .opn i := by simpa using h1
      subst ho
      obtain ⟨hq1, hq2⟩ := hQ
      simp only [contigOp, Bool.and_eq_true, beq_iff_eq] at hct
      obtain ⟨hb, hct⟩ := hct; subst hb
      simp only [trunT] at hT
      cases hci : caps[i]? with
      | none => rw [hci] at hT; simp at hT
      | some ci =>
        rw [hci] at hT; simp only at hT
        obtain ⟨r, ho, hT'⟩ := Option.bind_eq_some_iff.mp hT
        rcases r with _ | ⟨rows, rest⟩
        · simp at hT'
        · have hrest := openAllT_true_rest S L ci ps body rest rows ho
          have hm' : (caps.map shp)[i]? = some (ci.ht, ci.wd, ci.lv) := by rw [List.getElem?_map, hci]; rfl
          have hn : opnB S.occ t (caps.map shp) i = ps.length * (S.lb ci + 32 * (ci.ht - ci.lv)) := by
            rw [opnB, hm', hq1]; rfl
          have hbuf : buf = [] := by rw [hR.buf]; simp
          have hR' : RSB π L P (o + ps.length * (S.lb ci + 32 * (ci.ht - ci.lv))) 0 st buf rest
              (h ++ [Ev.query rows]) :=
            ⟨by rw [hrest, hR.body, List.drop_drop], by rw [hbuf]; simp, Nat.zero_le _, hR.fm,
              by rw [samples_query]; exact hR.len, by rw [samples_query]; exact hR.hist⟩
          have hw' : ∀ j, S.rw (Lvm.FS.nReads (h ++ [Ev.query rows]) + j) = ws.getD j 8 := by
            intro j; rw [Lvm6.X.nReads_query]; exact hw j
          obtain ⟨e1, e2, evs, e3, e4⟩ := ih rows os ws P _ 0 st buf caps rest _ h' (h2 rows) (hq2 rows) hw' hR'
            hP (by rw [hm, msgsOp, hn]) hct hT'
          rw [← hn] at e4
          refine ⟨e1, ?_, Ev.query rows :: evs, by rw [e3, List.append_assoc]; rfl, List.Forall₂.cons trivial e4⟩
          rw [e2, commits_snoc]; simp [commits, capsOp, hn]

/-- Truncated Shape-B rows under `cap`: `projectedRow` with `z = 0`. -/
def rowsBT (i : Nat) (L : Log) (cap : List Digest) (p : Nat) : List K :=
  Lvm.X.xRowOf Lvm.X.decLE (occB i) (Leaf.expand (8 * occB i) (p % 2 ^ htB i)
    ((projectedRead (htB i - lvB i) L cap (p % 2 ^ htB i)).getD []))

theorem capEntBT (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (x : List UInt8) (L : Log) (π : Proof) {i : Nat} (hi : i < 3) :
    capEntT ((schemeBU Φ vk P₂ ok₂).atS x) L π (htB i, zpB i + occB i, 8 * (capWB i - 5)) =
      (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDB hi
  have hcO' : ((schemeBU Φ vk P₂ ok₂).atS x).capOf (htB i) (zpB i + occB i) = lvB i := hcO
  have hoc' : ((schemeBU Φ vk P₂ ok₂).atS x).occ (htB i) (zpB i + occB i) = occB i := hoc
  have hci : ((schemeBU Φ vk P₂ ok₂).atS x).capI (htB i) (zpB i + occB i)
      (π.data.toList.drop (8 * (capWB i - 5))) = ⟨htB i, zpB i + occB i, lvB i, capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntT, hci]
  congr 2; funext p
  unfold wordOfTrunc Scheme.lb Scheme.padRow padRowOf rowsBT
  rw [hoc', Nat.min_eq_left (by omega : occB i ≤ zpB i + occB i), Nat.add_sub_cancel,
    ← projectedRead_eq_leafBytesTrunc L ⟨htB i, zpB i + occB i, lvB i, capB π i⟩ p]
  apply congrArg (List.append (List.replicate (zpB i) 0))
  unfold rowOf xRowOf
  apply List.map_congr_left
  intro j _
  show kOfBytes _ = decLE _
  rw [kOfBytes_decLE, List.take_take, Nat.min_self]

theorem exT_runB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (fsQB π) zeroDL L 1 = some a₁ ∧
      trunT ((schemeBU Φ vk P₂ ok₂).atS x) true L (P₂ x) a₁ [] [] (π.data.toList.drop 824) [] = some (true, h) := by
  unfold ExT at hE
  have hh : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1; subst hb
    refine ⟨rfl, e₁.2, ?_, hr⟩
    show ((fmAns (fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQB π 1 st).map Prod.snd) = _
    rw [fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 824))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem front_histBT (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : QLen tPB (P₂ x))
    (hE : ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (htB i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (capB π i) p)) ∧
      List.Forall₂ (EvSrcB ((schemeBU Φ vk P₂ ok₂).atS x) π L) srcsB h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exT_runB Φ vk P₂ ok₂ hE
  have hR : RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDB
  have hw : ∀ k, ((schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17B)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17B) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunT_frontB ((schemeBU Φ vk P₂ ok₂).atS x) (fun _ => rfl) π L tPB
    (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B)) 1 824 0 a₁ [] [] _ [] h hF hQ hw hR
    (by simp [msgsB]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((schemeBU Φ vk P₂ ok₂).atS x).capOf ((schemeBU Φ vk P₂ ok₂).atS x).occ tPB
      (([] : List CapI).map shp) (V.widths (sched6B P17B)) 824 (opsOf (levsB P17B) (sched6B P17B)) =
      (List.range 3).map (fun i => (htB i, zpB i + occB i, 8 * (capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => capEntBT Φ vk P₂ ok₂ x L π (List.mem_range.1 hi)

end Lvm6.CompactB

namespace Lvm6
/-- In the compact branch only, a 368-byte opening record has a 233-byte
leaf query. Both schedules and their common header avoid that length. -/
theorem shortLeaf_lengthRule :
    Lvm.FS.Scheme.LengthRule
      (7 :: 856 :: (V.fsLens (levsB P17B) (sched6B P17B) ++ V.fsLens P17.levs (sched6 P17)))
      [233, 256, 368, 512, 1024] := by
  unfold Lvm.FS.Scheme.LengthRule
  decide +kernel
end Lvm6
