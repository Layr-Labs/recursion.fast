-- Two-shape union scheme of `P17` (fallback) and Shape B (`P17B`, `M = 22`) over unified 252-bit tag-0 `Lvm.FS.Scheme`:
-- `levs3`, `r3`, `scheme3`, `schemeBU`, `caps3_P17`, `caps3_P17B`, `agree3A`, `agree3B`, `V3_off`, `Ex3_off`,
-- `V3_on`, `Ex3_on`, `K0`, `K3`, `K3_ext_off`, `εFS_K3`.
import Lvm6UnionBV
import Lvm6UnionBCongr
import Lvm6FormatP17B

/-!
# The two-shape union certificate (`P17` + Shape B)

* `capsAgree`, `capsAgree_mem`, `commitsIn_of_follows`.
* `levs3` (`P17.levs ++ levsB P17B`), `r3`, **`scheme3 Φ vk P₂ ok₂`**, **`schemeBU Φ vk P₂ ok₂`**.
* `caps3_P17`, `caps3_P17B`, `agree3A`, `agree3B`; **`V3_off`**, **`Ex3_off`**, **`V3_on`**, **`Ex3_on`**.
* **`K0`** (the deployed `P17` certificate into `Rel (accV (VScU3 VSB) vk)`), **`K3`**, **`K3_ext_off`**, **`K0_εB_eq`**.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps
open Lvm6.X (pick6)
open scoped NNReal ENNReal

/-! ## Shape agreement helpers -/

/-- Every commitment shape in `ops` has the same `capOfL` and `occL` in `L` and `L'`. -/
def capsAgree (L L' : List V.Lev) (ops : List Op) : Bool :=
  ops.all fun o => match o with
    | .cap ht w => V.capOfL L ht w == V.capOfL L' ht w && V.occL L ht w == V.occL L' ht w
    | _ => true

theorem capsAgree_mem {L L' : List V.Lev} {ops : List Op} (h : capsAgree L L' ops = true) {ht w : ℕ}
    (hm : Op.cap ht w ∈ ops) : V.capOfL L ht w = V.capOfL L' ht w ∧ V.occL L ht w = V.occL L' ht w := by
  have ha := List.all_eq_true.mp h (.cap ht w) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  exact ha

/-- A program following `ops` commits only at shapes appearing as `.cap` in `ops`. -/
theorem commitsIn_of_follows {K : ℕ → ℕ → Prop} :
    ∀ (p : VerifierProgram Bool) (ops : List Op), Follows p ops → (∀ ht w, Op.cap ht w ∈ ops → K ht w) →
      CommitsIn K p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, ops, h, hK => fun x => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k x) os (h.2 x) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, ops, h, hK => fun c => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k c) os (h.2 c) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, ops, h, hK => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsIn_of_follows k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, ops, h, hK => fun r => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k r) os (h.2 r) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)

/-! ## The two-shape union scheme -/

/-- The union's levels: `P17`'s, then Shape B's (`levsB P17B`; all 6 `(ht, wd)` keys are distinct). -/
def levs3 : List V.Lev := P17.levs ++ levsB P17B

/-- Read widths: `sched6B P17B`'s on version 3, `P17`'s (`none` -> base `rw`) otherwise. -/
def r3 (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else none

/-- **The union scheme**: `schemeOf (prog6 Φ) P17 vk` off version 3, `P₂` with check `ok₂` on version 3. -/
def scheme3 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mk3 (schemeOf (prog6 Φ) P17 vk) isBH P₂ ok₂ (V.capOfL levs3) (V.occL levs3) r3

/-- **Shape B's scheme in `P17`'s statement format**: `levsB P17B`'s caps and occupied words, `sched6B P17B`'s widths. -/
def schemeBU (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mkB (schemeOf (prog6 Φ) P17 vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

theorem caps3_P17 : capsAgree levs3 P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  unfold levs3; rw [opsOf_P17]; decide +kernel

theorem caps3_P17B : capsAgree levs3 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs3; decide +kernel

section Agree

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off version 3, `scheme3` agrees with `schemeOf (prog6 Φ) P17 vk`** at `P17`'s committed shapes. -/
theorem agree3A (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeOf (prog6 Φ) P17 vk).rwAt x
    unfold Scheme.rwAt
    show (match r3 x with | none => _ | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17 hm).1
  occ ht w hm := (capsAgree_mem caps3_P17 hm).2

/-- **On version 3, `scheme3` agrees with `schemeBU`** at `levsB P17B`'s committed shapes. -/
theorem agree3B (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r3 x with | none => _ | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17B hm).1
  occ ht w hm := (capsAgree_mem caps3_P17B hm).2

end Agree

/-! ## Congruences -/

theorem hdr6_some {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x = π.data.toList.take 824 := by
  unfold V.hdr6 at e
  split at e
  · exact (Prod.mk.inj (Option.some.inj e)).1.symm
  · cases e

theorem isBH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    isBH x = isB π := by
  rw [hdr6_some e, isBH_take π 824 (by norm_num)]

theorem agreeOff (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) :
    ∀ x body, (schemeOf (prog6 Φ) P17 vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((schemeOf (prog6 Φ) P17 vk).P x) ∧
        Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x) K := by
  intro x body e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, commitsIn_of_follows _ _ (prog6_sched Φ hF17 vk x) fun _ _ h => h, agree3A Φ vk P₂ ok₂ x hxb⟩

/-- **Off version 3, `scheme3`'s compiled verifier is `P17`'s.** -/
theorem V3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeOf (prog6 Φ) P17 vk).V c π :=
  UB.V_mk3_off c π (agreeOff Φ hF17 vk P₂ ok₂ π hb)

/-- **Off version 3, `scheme3`'s specification extractor is `P17`'s.** -/
theorem Ex3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeOf (prog6 Φ) P17 vk).Ex ext c π L :=
  UB.Ex_mk3_off (S₀ := schemeOf (prog6 Φ) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) ext c π L (agreeOff Φ hF17 vk P₂ ok₂ π hb)

theorem agreeOn (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hFB : ∀ x, isBH x = true → CommitsIn
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x)) (π : Proof) (hb : isB π = true) :
    ∀ x body, (schemeOf (prog6 Φ) P17 vk).hdr π = some (x, body) → isBH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (P₂ x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) K := by
  intro x body e
  have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, hFB x hxb, agree3B Φ vk P₂ ok₂ x hxb⟩

/-- **On version 3, `scheme3`'s compiled verifier is shape B's.** -/
theorem V3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeBU Φ vk P₂ ok₂).V c π :=
  UB.V_mk3_on c π (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-- **On version 3, `scheme3`'s specification extractor is shape B's.** -/
theorem Ex3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeBU Φ vk P₂ ok₂).Ex ext c π L :=
  UB.Ex_mk3_on (S₀ := schemeOf (prog6 Φ) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) (cB := V.capOfL (levsB P17B))
    (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B)))
    ext c π L (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-! ## The deployed `P17` knowledge certificate into `Rel (accV (VScU3 VSB) vk)` -/

section Snd

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)

/-- `node6V` at `V.Φ6 V.base6 hB` for `fallbackVS`. -/
theorem node6V_base6_Φ6 :
    Stmt.node6V (fun _ => fallbackVS (V.Φ6 V.base6 hB)) (Node.Asm.rest6 V.base6 hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS :=
  Stmt.node6V_of_eq (V.fallbackVS_Φ6 V.base6 hB) (Node.Asm.node6V_base6_fallback hB)

/-- **The deployed `P17` certificate into the final relation**, on `schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk`. -/
noncomputable def K0 (vk : Digest) :
    KCert (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (Rel (accV (VScU3 VSB) vk)) :=
  kcertMono
    (kcertAsmG (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
      (Xe6 V.base6 hB (node6V_base6_Φ6 hB) vk))
    (fun c w h => Rel_mono3 VSB vk c w (by rwa [VSc6_on hB]))

theorem K0_ε_eq (vk : Digest) : (K0 hB VSB vk).ε = 0 := rfl
theorem K0_εB_eq (vk : Digest) : (K0 hB VSB vk).εB = εI6 + 0 := rfl
theorem K0_ext (vk : Digest) : (K0 hB VSB vk).ext = ExtSpec6F (Whir.I6 P17) := rfl

/-- **The final knowledge certificate**: `P17` off version 3, `KB` on version 3. -/
noncomputable def K3 (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))) :
    KCert (scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)) :=
  UB.kcert3 (K0 hB VSB vk) KB

/-- The final extraction map off version 3 is `P17`'s `ExtSpec6F`. -/
theorem K3_ext_off (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hx : isBH x = false) :
    (K3 hB VSB P₂ ok₂ vk KB).ext c x h = ExtSpec6F (Whir.I6 P17) c x h := by
  have e := UB.kcert3_ext (S₀ := schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3) (cB := V.capOfL (levsB P17B))
    (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B))) (K0 hB VSB vk) KB c x h
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at e
  exact e

/-- **On an available log of the final certificate, a non-version-3 `P17` replay satisfies `G6`.** -/
theorem g6_of_avail3 (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false)
    (hμ : Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc : ((scheme3 (V.Φ6 V.base6 hB) vk P₂ ok₂).V c π).runLog L = some true)
    (hE : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    X.G6 (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) x h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  have hE3 := (Ex3_off (V.Φ6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk P₂ ok₂
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by
    rw [(X.Ex_hdr hE).1]
    change isBH (π.data.toList.take 824) = false
    rw [isBH_take π 824 (by norm_num)]
    exact hb
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (K0 hB VSB vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  have hD : (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SI6G (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) P17 vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

end Snd

end Lvm6.Cert
