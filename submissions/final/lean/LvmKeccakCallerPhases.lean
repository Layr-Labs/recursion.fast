import LvmSpongeTableLink
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal
structure CHRel (h ys:ℕ) (col:ℕ→K):Prop where
  region:RegionValid h col
  out:OutRel h 4 col (chY h ys col)
  bits:LinkBits h ys col
  consts:ConstLanes h col
def ksYRow (hk y2:ℕ) (main ks:ℕ→K) (i l:ℕ):K:=ksY hk y2 main ks l i
structure KSRel (hk xl y2:ℕ) (rows:List ℕ) (main ks:ℕ→K) (M X:ℕ→ℕ→K):Prop where
  region:RegionValid hk ks
  out:OutRel hk 25 ks (ksY hk y2 main ks)
  link:SpongeLink hk rows ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X)
theorem spongeRel_of_KSRel {hk xl y2:ℕ} {rows:List ℕ} {main ks:ℕ→K} {M X:ℕ→ℕ→K}
    (H:KSRel hk xl y2 rows main ks M X) (h0:0∉rows) :
    SpongeRel hk ks (ksYRow hk y2 main ks) (ksMsg (ksSplitN hk xl) M X) (fun i ↦ decide (i∈rows)) where
  out i hi l hl:=H.out l hl i hi
  link i hi l hl:=by simpa using H.link i hi l hl
  cont0:=by simpa using h0
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ} {εmax T:ℝ≥0∞}
def CallerClaims (h nt:ℕ) (qk:ℕ→K) (Y:ℕ→ℕ→K)
    (co:List E × List E × (List ColumnClaim × List E × List E) × (E × (List E→E))):Prop :=
  RingColTrue h qk co.2.2.2∧(∀ c∈co.2.2.1.1,colTrue h qk c)∧TiedTrue h nt Y co.1 co.2.1
def ChLinkClaims (h:ℕ) (col:ℕ→K) (lo:ChLinkOut):Prop :=
  RingColTrue h col lo.ringIn∧RingColTrue h col lo.ringY∧ConstClaims h col lo.shift.1
noncomputable def chPhaseSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (P ys:ℕ)
    (hys:ys % 4=0) (hys':ys / 4 < 16) (col:β→ℕ→K) (R:β→Prop)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax)
    (hr0:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + 0≤εmax)
    (hrT:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T≤εmax)
    (hrL:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) +
      (((P + 4 + 9:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0)≤εmax) :
    Spec (callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
        VerifierProgram.ret (co,lo))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q)∧R q))
      (fun out hist ↦ (out.1.1.length=P + 4∧out.1.2.1.length=25 ∧
        out.2.shift.1.length=P + 4) ∧
        Doomed C (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q))
          out.1∧ChLinkClaims (P + 4) (col q) out.2∧R q) hist)
      εmax (((P + 4:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard P 4 (by norm_num) col (fun q ↦ chY (P + 4) ys (col q))
      (fun q ↦ LinkBits (P + 4) ys (col q)∧ConstLanes (P + 4) (col q)∧R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,ho,hb,hc,hR⟩ ↦ ⟨⟨hv,ho,hb,hc⟩,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco:co.1.length=P + 4∧co.2.1.length=25 then
    ((chLinkSpec hst hcard (P + 4) ys hys hys' col
        (fun q ↦ CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) co∧R q) h2 hr0 hrT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun q ⟨hb,hc,⟨hring,hcol,htied⟩,hR⟩ ↦
        ⟨hring,hcol,htied,hb,hc,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co,lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1,hco.2,hd.1⟩,
        Doomed.mono hd.2 fun _ ⟨hcl,⟨hin,hy,hcc⟩,hR⟩ ↦ ⟨hin,hy,hcc,hcl,hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1,hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
def KsLinkClaims (hk xl:ℕ) (ks:ℕ→K) (Y M X:ℕ→ℕ→K)
    (lo:List E × (List E × E) × List E):Prop :=
  KsClaims hk xl ks Y M X (lo.1.drop hk) lo.2.1.1 lo.2.2
noncomputable def ksPhaseSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (Pk xl y2:ℕ)
    (hxl:xl≤Pk + 4) (rows:List ℕ) (hnd:rows.Nodup)
    (hrows : ∀ i∈rows,1≤ i∧i < 2 ^ (Pk + 4)) (main ks:β→ℕ→K) (M X:β→ℕ→ℕ→K)
    (R:β→Prop) (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax)
    (hT:T≤εmax)
    (hrL:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0)≤εmax) :
    Spec (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
        VerifierProgram.ret (co,lo))
      (Doomed C (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q)∧R q))
      (fun out hist ↦ (out.1.1.length=Pk + 4∧out.1.2.1.length=25 ∧
        out.2.2.1.1.length=Pk + 4)∧Doomed C (fun q ↦
        CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.1 ∧
        KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q) out.2 ∧
          R q) hist)
      εmax (((Pk + 4:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  ((callerSpec hst hcard Pk 25 le_rfl ks (fun q ↦ ksY (Pk + 4) y2 (main q) (ks q))
      (fun q ↦ SpongeLink (Pk + 4) rows (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q))
        (ksMsg (ksSplitN (Pk + 4) xl) (M q) (X q))∧R q) h46 hrL).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,ho,hl,hR⟩ ↦ ⟨⟨hv,ho,hl⟩,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun co ↦
  if hco:co.1.length=Pk + 4∧co.2.1.length=25 then
    ((ksLinkSpec hst hcard (Pk + 4) xl hxl rows hnd hrows ks
        (fun q ↦ ksYRow (Pk + 4) y2 (main q) (ks q)) M X
        (fun q ↦ CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) co∧R q)
        h2 hT).mono
      (fun _ hd ↦ Doomed.mono hd.2.2 fun _ ⟨hl,⟨hring,hcol,htied⟩,hR⟩ ↦
        ⟨hring,hcol,htied,hl,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lo ↦
    (Spec.ret (co,lo)).mono
      (fun _ hd ↦ ⟨⟨hco.1,hco.2,hd.1⟩,Doomed.mono hd.2 fun _ ⟨hcl,hk,hR⟩ ↦ ⟨hk,hcl,hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hco ⟨hd.1,hd.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def kgSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (P ys Pk xl y2:ℕ)
    (hys:ys % 4=0) (hys':ys / 4 < 16) (hxl:xl≤Pk + 4) (rows:List ℕ)
    (hnd:rows.Nodup) (hrows : ∀ i∈rows,1≤ i∧i < 2 ^ (Pk + 4))
    (col main ks:β→ℕ→K) (M X:β→ℕ→ℕ→K) (R:β→Prop)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax)
    (hr0:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + 0≤εmax)
    (hrK:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) +
      (((Pk + 4:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0)≤εmax)
    (hrL:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) +
      (((P + 4 + 9:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0)≤εmax)
    (hrKL:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) +
      (((Pk + 4 + 5:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0)≤εmax) (hT:T≤εmax) :
    Spec ((callerProg (P + 4) >>= fun co ↦ chLinkProg (P + 4) ys >>= fun lo ↦
          VerifierProgram.ret (co,lo)) >>= fun ch ↦
        (callerProg (Pk + 4) >>= fun co ↦ ksLinkProg (Pk + 4) xl rows >>= fun lo ↦
          VerifierProgram.ret (co,lo)) >>= fun kso ↦ VerifierProgram.ret (ch,kso))
      (Doomed C (fun q ↦ CHRel (P + 4) ys (col q) ∧
        KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q)∧R q))
      (fun out hist ↦ ((out.1.1.1.length=P + 4∧out.1.1.2.1.length=25 ∧
          out.1.2.shift.1.length=P + 4)∧(out.2.1.1.length=Pk + 4 ∧
          out.2.1.2.1.length=25∧out.2.2.2.1.1.length=Pk + 4))∧Doomed C (fun q ↦
        (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) out.1.1 ∧
          ChLinkClaims (P + 4) (col q) out.1.2) ∧
        (CallerClaims (Pk + 4) 25 (ks q) (ksY (Pk + 4) y2 (main q) (ks q)) out.2.1 ∧
          KsLinkClaims (Pk + 4) xl (ks q) (ksYRow (Pk + 4) y2 (main q) (ks q)) (M q) (X q)
            out.2.2)∧R q) hist)
      εmax (((P + 4:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  (chPhaseSpec hst hcard P ys hys hys' col
      (fun q ↦ KSRel (Pk + 4) xl y2 rows (main q) (ks q) (M q) (X q)∧R q) h46 h2 hr0 hrK
      hrL).bind' fun ch ↦
  if hch:ch.1.1.length=P + 4∧ch.1.2.1.length=25∧ch.2.shift.1.length=P + 4 then
    ((ksPhaseSpec hst hcard Pk xl y2 hxl rows hnd hrows main ks M X
        (fun q ↦ (CallerClaims (P + 4) 4 (col q) (chY (P + 4) ys (col q)) ch.1 ∧
          ChLinkClaims (P + 4) (col q) ch.2)∧R q) h46 h2 hT hrKL).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun _ ⟨hk,hc,hR⟩ ↦ ⟨hc.1,hc.2,hk,hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun kso ↦
    (Spec.ret (ch,kso)).mono
      (fun _ hd ↦ ⟨⟨hch,hd.1⟩,Doomed.mono hd.2 fun _ ⟨hc,hk,hR⟩ ↦ ⟨hk.1,hk.2,hc,hR⟩⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hch hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm.KG
