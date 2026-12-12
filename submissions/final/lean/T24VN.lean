/-
R10: the T24 step verifier on a regenerated T24 node circuit (V1's `F24` decision, R10). `VSc24R4` verified R4's
prototype proofs, whose node circuit is the PARENT's (`base6`, relocated by `relocTi`); the R10 prover embeds the
re-exported T24 circuit (`qexportt24`), so its step proofs are proofs of that circuit. `VSc24N Ti P` is `VSc24R4`
with the instance of the regenerated layout (`tiOfLM24 lay (progMbT24 lay)`) and its class table `P`, the public
words and the accumulator fix built as `inst6F` builds them (`pwOfW`, `accFix`). The harness (`qbadge24 evaln`)
evaluates the 11 guard conjuncts on the same layout and class table first and refuses if any is false (the deployed
`VSc6` likewise branches on `guard6`). Model-assisted (claude-opus-5-5) development code, not a certificate.
-/
import T24V
import T24Guard

namespace Lvm6.V.T24N

open Lvm6.V Lvm6.V.T24

/-- **The KS link's continuation rows for a child of `B` transcript blocks**: the parent's `SP.contRows6` with its
`4020` (the parent child's `B`) as a parameter; `K₁ = 7567`, `K₂ = 8032` are unchanged (key-leaf rows
`SPLIT + 399`, `SPLIT + 864`). R4's leaf prototype kept `B = 4020` (its node `Q` was the parent's), so V1 never
exercised this; the T24 prover sizes every step's sponge region for its T24 child, `B = 4159`. -/
def contRowsOf (B : ℕ) : List ℕ :=
  ((List.range (B - 1)).map (· + 1) ++ (List.range 31).map (7567 + 1 + ·)) ++ (List.range 31).map (8032 + 1 + ·)

theorem contRowsOf_parent : contRowsOf 4020 = Lvm6.SP.contRows6 := rfl

/-- The T24 child's transcript blocks (`Lvm6.Node.T24.lkB`, the sponge rows of a T24 proof's own transcript). -/
def bT24 : ℕ := 4159

/-- `fSpongePhase24` with the T24 child's continuation rows. -/
def fSpongePhase24N (sh : Lvm6.Shape) : VF PhF :=
  if decide (SP.SpShapeOK sh) then
    VF.bind (fSpCaller6 13) fun o => VF.bind (fKsLink 13 10 (contRowsOf bT24)) fun lk => VF.pure (spSF24 o lk)
  else fun _ _ => none

def fRest24N (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (x : Lvm6.Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePh24 sh x) fun t =>
  VF.bind (fSpongePhase24N sh) fun s =>
  VF.bind (fTypedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2 P.eval) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase24 sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhir cl.f cl.v)

/-- **The executable T24 decision**: `F24` with `fSpongePhase24N`. -/
def F24N (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match (VF.bind (fCommit6 sh) fun c0 => fRest24N inst P sh (Lvm6.hdrView sh (hdrBytes sh π)) c0) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- Diagnostics: `claimOf24F` whose batched weight traces its point and each placed claim's weight. -/
def claimOf24FD (sl : List SliceF) (st : List FClaim)
    (o : ((List Lvm.FE2 × List Lvm.FE2) × (List Lvm.FE2 × List Lvm.FE2)) × Lvm.FE2) : FClaim :=
  let fv (v : Lvm.FE2) : String := s!"{v.re.val.toNat}:{v.im.val.toNat}"
  let pl := placeRingF24 (ringOfF (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2) (ringOfF (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st
  let b := batchF o.2 pl
  ⟨fun x => dbgTrace s!"[F24N] WX {x.map fv}" fun _ => dbgTrace s!"[F24N] WS {pl.map fun c => fv (c.f x)}" fun _ =>
    b.f x, b.v⟩

def fRingPhase24D (sh : Lvm6.Shape) (sl : List SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ + 3) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64 ∧
      (∀ c ∈ sl, c.pt.length = sh.M) ∧ sl.length = 2)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 33) fun as =>
  VF.guard (powHead sh.gRing as) (VF.pure (claimOf24FD sl st (ringOut6F as)))

/-- Diagnostics: `fWhir` with the claimed sum `σ` traced on entry to levels 1–3 and to the final level. -/
def fWhirD (f : List Lvm.FE2 → Lvm.FE2) (v : Lvm.FE2) : VF Bool :=
  let fv (v : Lvm.FE2) : String := s!"{v.re.val.toNat}:{v.im.val.toNat}"
  let tr (k : String) (g : (List Lvm.FE2 → Lvm.FE2) → Lvm.FE2 → VF Bool) :
      (List Lvm.FE2 → Lvm.FE2) → Lvm.FE2 → VF Bool :=
    fun φ σ => dbgTrace s!"[F24N] SIGMA {k} {fv σ}" fun _ => g φ σ
  fMid 16 0 17 6 20 18 19 117 6 14 true
    (tr "s1" (fMid 16 1 13 4 18 18 7 56 7 18 false
      (tr "s2" (fMid 16 2 9 4 18 15 3 28 7 20 false (tr "s3" (fMid 13 3 5 4 15 12 3 28 8 12 false
        (tr "s4" fFin)))))))
    (fun y => f ((padF y).drop 6 ++ (padF y).take 6)) v

/-- Diagnostics: `F24N` with each phase traced. -/
def F24ND (inst : Inst24) (P : PT) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  let x := Lvm6.hdrView sh (hdrBytes sh π)
  let body : VF Bool := VF.bind (tagF "commit" (fCommit6 sh)) fun c0 =>
    VF.bind (tagF "tree phase" (fTreePh24 sh x)) fun t =>
    VF.bind (tagF "sponge phase (B 4159)" (fSpongePhase24N sh)) fun s =>
    VF.bind (tagF "typed phase" (fTypedPhase24 sh (inst x).1 (inst x).2.1 (inst x).2.2 P.eval)) fun ty =>
    let fv (v : Lvm.FE2) : String := s!"{v.re.val.toNat}:{v.im.val.toNat}"
    dbgTrace s!"[F24N] VALS {((c0 :: (t.2 ++ (s.2 ++ ty))).map fun c => fv c.v)}" fun _ =>
    dbgTrace s!"[F24N] SLICES T {t.1.s.map fv} S {s.1.s.map fv}" fun _ =>
    dbgTrace s!"[F24N] SPTS T {t.1.pt.map fv} S {s.1.pt.map fv}" fun _ =>
    VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
      (VF.bind (tagF "ring phase" (fRingPhase24D sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty))))) fun cl =>
        dbgTrace s!"[F24N] BATCHED {fv cl.v}" fun _ =>
        VF.bind (tagF "whir" (fWhirD cl.f cl.v)) fun b => dbgTrace s!"[F24N] whir result {b}" fun _ => VF.pure b)
  match body π acc.reverse with
  | some (b, []) => b
  | some (_, r) => dbgTrace s!"[F24N] {r.length} transcript entries left" fun _ => false
  | none => false

/-- The T24 instance of a header: the regenerated instance, its public words and the accumulator fix. -/
def instN (Ti : Ty.TInst6) : Inst24 := fun x =>
  (Ti, Lvm6.Cert.pwOfW (Lvm6.QD.pubBase Ti) (Lvm6.hdrBytes x).toArray, accFix x)

/-- **The T24 step verifier on a regenerated circuit** (`VSc24R4` without `relocTi`, at the T24 instance). -/
def VSc24N (Ti : Ty.TInst6) (P : PT) : Lvm.T.SProg := fun vk c π =>
  VS6 shV24 (F24N (instN Ti) P P17T24) vk c π

/-- Diagnostics: `VSc24N` with each phase traced (`F24D`). -/
def VSc24ND (Ti : Ty.TInst6) (P : PT) : Lvm.T.SProg := fun vk c π =>
  VS6 shV24 (F24ND (instN Ti) P P17T24) vk c π

open Lvm Lvm.Loop Lvm.Typed Lvm6.LayData Lvm6.Node.Dep Lvm6.Node.T24 in
/-- **The 11 guard conjuncts on a T24 instance** (`qguardt24`'s list, `staticOk6`'s order with the T24 twins). -/
def staticOkT24 (Ti : Ty.TInst6) (P : PT) : Bool :=
  let bs := Lvm6.Node.Ti.regBase6 Ti.lay .sflat
  let bg := Lvm6.Node.Ti.regBase6 Ti.lay .sigma
  Lvm6.Gsp.okBX Ti.lay Ti.Q && Lvm6.Gsp.regsOkBH Ti && phiChkG Ti.Q Ti.lay P && Lvm6.Mb.mbLinB6 Ti.mbT &&
    tyLayOkRB Ti bs bg && oneB Ti && mapsFitRB24 Ti Lvm6.Ty.L6 && nodeLayB3T24 Ti &&
    Lvm6.Gsp.grdBX Ti (cellPar6 bs bg) && ksAliasBH24 Ti && Lvm6.Gsp.asmB6H Ti

/-- The T24 instance of a layout hex and its class-table hex, if the layout decodes. -/
def tiOfHex (layHex phiHex : String) : Option (Ty.TInst6 × PT) :=
  (Lvm6.LayData.LayP.ofHex layHex).map fun p ↦
    let lay := Lvm6.Node.T24.layOfP24 p
    (Lvm6.Node.T24.tiOfLM24 lay (Lvm6.Node.T24.progMbT24 lay), PT.ofHex phiHex)

end Lvm6.V.T24N
