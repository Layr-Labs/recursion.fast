-- New for H6 (shape B, helper L1f): the B opening facts on available version-3 logs of the final certificate
-- `K3 … KB` (the analogue of `ext_of_avail3`): `final_good` at `K3`, `Ex3_on` to shape B's replay, and `SIB`'s
-- post-condition (`ExtB`'s pinned history and `RGB`'s tied multiaffine claim with `GWB`), `IDB = IDBc` by `rfl`.
import Lvm6VBK
import Lvm6UnionBExtB

/-!
# The B opening facts on available logs

* `ext_of_availG` (any program with B's specification), **`ext_of_availB`**: on a version-3 proof, an available log of `K3 … KB` whose replay is `(x, h)` gives
  `IDB.pinned h` and a tied multiaffine claim with `GWB`.
-/

set_option autoImplicit false

namespace Lvm6.VB

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

section Gen

variable (P : List UInt8 → VerifierProgram Bool)
  (SI : ∀ x, Spec (P x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
    ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0)
  (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hB : V.staticOk6 V.base6 = true) (vk : Digest)

/-- **On an available version-3 log, the replayed history carries the B opening facts** (any program `P` with
shape B's specification, following B's operations). -/
theorem ext_of_availG (L : Log) (c : Digest) (π : Proof) (x : List UInt8) (h : List Ev) (hb : isB π = true)
    (hμ : Scheme.μ (K3 hB VSB P (ok₂ vk) vk (KBg P SI hF hB vk)) L < 1)
    (hacc : ((scheme3 (ΦU hB) vk P (ok₂ vk)).V c π).runLog L = some true)
    (hE : (schemeBU (ΦU hB) vk P (ok₂ vk)).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hE3 := (Ex3_on (ΦU hB) vk P (ok₂ vk) hFB
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = true := by
    rw [(Ex_hdrB (Φ := ΦU hB) (vk := vk) (P₂ := P) (ok₂ := ok₂ vk) hE).1, isBH_take π _ (by decide)]; exact hb
  change (if isBH x = true then P x else _).Reachable h at hr
  change (if isBH x = true then P x else _).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then (KBg P SI hF hB vk).B x h else _) at hBd
  rw [hxb] at hr ha hBd
  simp only [↓reduceIte] at hr ha hBd
  have hD : (SI x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  obtain ⟨⟨hp, -⟩, hrg⟩ := (SI x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
  exact ⟨hp, hrg⟩

end Gen

/-- **`ext_of_availG` at shape B's certificate `KB`.** -/
theorem ext_of_availB (hB : V.staticOk6 V.base6 = true) (vk : Digest) (L : Log) (c : Digest) (π : Proof)
    (x : List UInt8) (h : List Ev) (hb : isB π = true)
    (hμ : Scheme.μ (K3 hB VSB P₂ (ok₂ vk) vk (KB hB vk)) L < 1)
    (hacc : ((scheme3 (ΦU hB) vk P₂ (ok₂ vk)).V c π).runLog L = some true)
    (hE : (schemeBU (ΦU hB) vk P₂ (ok₂ vk)).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    Whir.IDB.pinned h ∧ ∃ cl : StackClaim6, cl.Multiaffine 23 ∧
      (∀ q ∈ Whir.IDB.ball h, cl.Holds 23 q → q ∈ Whir.IDB.cands h) ∧ Whir.GWB cl h :=
  ext_of_availG P₂ (SIB hB) followsP₂ hB vk L c π x h hb hμ hacc hE

end Lvm6.VB
