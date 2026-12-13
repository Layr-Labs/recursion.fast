import Wire26
set_option autoImplicit false
set_option maxRecDepth 145000
set_option maxHeartbeats 4500000
namespace Lvm6.Cert.B26
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal
def levs3 : List V.Lev := P17.levs ++ levsB _root_.Wide.P17Bwide
def r3 (Φ : Phases) (vk : Digest) (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B _root_.Wide.P17Bwide)) else (schemeU Φ vk).rwX x

def scheme3 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mk3 (schemeU1 Φ vk) isBH P₂ ok₂ (V.capOfL levs3) (V.occL levs3) (r3 Φ vk)

def schemeBU (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mkB (schemeU1 Φ vk) P₂ ok₂ (V.capOfL (levsB _root_.Wide.P17Bwide)) (V.occL (levsB _root_.Wide.P17Bwide))
    (fun _ => some (V.rwOf (sched6B _root_.Wide.P17Bwide)))

theorem caps3_P17 : capsAgree levs3 P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  unfold levs3; decide +kernel

theorem caps3_P17B : capsAgree levs3 (levsB _root_.Wide.P17Bwide) (opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) = true := by
  unfold levs3; decide +kernel

section Agree

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

theorem agree3A (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeU1 Φ vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeU1 Φ vk).rwAt x
    unfold Scheme.rwAt
    show (match r3 Φ vk x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n)) =
      (match (schemeU Φ vk).rwX x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n))
    rw [r3, hb]
    rfl
  cap ht w hm := ((capsAgree_mem caps3_P17 hm).1).trans (capsAgree_mem caps_P17_union hm).1.symm
  occ ht w hm := ((capsAgree_mem caps3_P17 hm).2).trans (capsAgree_mem caps_P17_union hm).2.symm

theorem agree3B (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r3 Φ vk x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17B hm).1
  occ ht w hm := (capsAgree_mem caps3_P17B hm).2

end Agree

theorem agreeOff (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    ∀ x body, (schemeU1 Φ vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((schemeU1 Φ vk).P x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeU1 Φ vk).atS x) K := by
  intro x body e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  have hxf : V.isFH x = false := by rw [isFH_of_hdr e]; exact hf
  exact ⟨hxb, _, commitsU1 Φ hF17 vk x hxf, agree3A Φ vk P₂ ok₂ x hxb⟩

theorem V3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeU Φ vk).V c π :=
  (UB.V_mk3_off c π (agreeOff Φ hF17 vk P₂ ok₂ π hb hf)).trans (VU1_off Φ vk c π hf)

theorem Ex3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) (hf : V.isF π = false) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeU Φ vk).Ex ext c π L := by
  have h1 : (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeU1 Φ vk).Ex ext c π L := by
    unfold scheme3
    exact UB.Ex_mk3_off ext c π L (agreeOff Φ hF17 vk P₂ ok₂ π hb hf)
  exact h1.trans (ExU1_off Φ vk ext c π L hf)

theorem agreeOn (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hFB : ∀ x, isBH x = true → CommitsIn
      (fun ht w => Op.cap ht w ∈ opsOf (levsB _root_.Wide.P17Bwide) (sched6B _root_.Wide.P17Bwide)) (P₂ x)) (π : Proof) (hb : isB π = true) :
    ∀ x body, (schemeU1 Φ vk).hdr π = some (x, body) → isBH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (P₂ x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) K := by
  intro x body e
  have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, hFB x hxb, agree3B Φ vk P₂ ok₂ x hxb⟩

section Snd

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)
noncomputable def K3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))) :
    KCert (scheme3 (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)) :=
  UB.kcert3 (K1 hB VSB vk) KB

theorem K3_ext_off (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hx : isBH x = false) :
    (K3 hB VSB P₂ ok₂ vk KB).ext c x h = ExtSpec6 (Whir.I6U (shOf x)) c x h := by
  have e := UB.kcert3_ext (S₀ := schemeU1 (ΦU hB) vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3 (ΦU hB) vk) (cB := V.capOfL (levsB _root_.Wide.P17Bwide))
    (oB := V.occL (levsB _root_.Wide.P17Bwide)) (rB := fun _ => some (V.rwOf (sched6B _root_.Wide.P17Bwide))) (K1 hB VSB vk) KB c x h
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at e
  have e2 : (K1 hB VSB vk).ext c x h = ExtSpec6 (Whir.I6U (shOf x)) c x h := by
    rw [K1_ext]; rfl
  unfold K3
  rw [e, e2]

end Snd
theorem ok_schemeBU (Φ : Phases) (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok' : Digest → List UInt8 → Bool) (c : Digest) (x : List UInt8) : (schemeBU Φ vk P ok').ok c x = ok' c x := rfl

end Lvm6.Cert.B26
