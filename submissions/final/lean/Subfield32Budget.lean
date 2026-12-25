import CompactBCert
import Subfield32FDLane
import Subfield32Fold
import CombinedEnd
import Subfield32TwinVTwBFast
import Lvm6Inner4Node
import PackedBundle0209
import Subfield32Frame
import PackedBundle0181Part1
import PackedBundle0231
import Lvm6XDescIR
import Lvm6XBExp
import PackedBundle0245Part1
import Lvm6VPhiRK
import PackedBundle0240Part1
import PackedBundle0237

section BroadPackedBundle0293
section ScopeSubfield32Desc



set_option autoImplicit false
set_option maxRecDepth 100000
namespace Lvm6.Subfield32.Desc
open RecursionFast Lvm.X Lvm.Nb Finset Lvm6.FD Lvm6.X Lvm6.XGB Lvm6.XB Lvm6.CompactB
def foldsIR (h : ℕ) : (m j : ℕ) → (bf ch : ℕ → ℕ) → XIR
  | _, 0, _, _ => .blk []
  | m, j + 1, bf, ch => .seq (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0))
      (foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)))

def trIR (h m j : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR := .seq (foldsIR h m j bf ch) (tabsIR j m tb tS bf j)

def tr0IR (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIR h base (bf 0)) (trIR h 0 6 bf ch tb tS)

def trM (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' ℓ colB' str' hA colB str) (trIR h 0 ℓ bf ch tb tS)

def tr0M (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IR h base bf ch tb tS)

def trF (κ ℓ sA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (startIR κ ℓ sA colB str) (trIR h 0 ℓ bf ch tb tS)

def tr0IRB (h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (expIRB h base (bf 0)) (trIR h 0 6 bf ch tb tS)

def tr0MB (κ' ℓ' colB' str' hA colB str h base : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) : XIR :=
  .seq (glueIR κ' ℓ' 6 colB' str' hA colB str) (tr0IRB h base bf ch tb tS)

def laneX (N ℓ m B : ℕ) (ld : XIR) : XIR := .seq ld (.seq (Lvm6.Subfield32.FD.laneIR N ℓ m B) (cpyX ℓ B))

def lanesX (N ℓ m B : ℕ) (ld : XIR) (n : ℕ) : XIR := .loopK cLn nLn (toWord n) (laneX N ℓ m B ld)

def roundL (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq g.sb (.seq (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) (.seq (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) (.seq (lanesX N ℓ g.m B g.ld g.n) (.blk [.op .add rRd rRd cOne]))))

def groupX (N ℓ B colB str : ℕ) (g : GroupX) : XIR :=
  .seq (.blk [.const nRd (toWord g.nr)]) (.loopK cRd nRd (toWord g.nr) (roundL N ℓ B colB str g))

def groupsX (N ℓ B colB str : ℕ) : List GroupX → XIR
  | [] => .blk []
  | g :: gs => .seq (groupX N ℓ B colB str g) (groupsX N ℓ B colB str gs)

def laneB2 (N ℓ B colB str d : ℕ) : XIR :=
  .seq (sIR [.cst bU (toWord str), .op .mul Lvm6.X.bT bQ bU, .cst bU (toWord colB), .op .add ySr Lvm6.X.bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))])
    (.seq (mcpLoop (d + 1))
    (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
    (.seq (.blk [.const rA0 (toWord (rwA B ℓ))])
    (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ))
    (.seq (sIR [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
        .cst Lvm6.X.bN2 (toWord (2 ^ ℓ))])
    (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody)
      (sIR [.op .add bQ bQ cOne])))))))

def sbIR (N ℓ B colB str d tS K : ℕ) : XIR :=
  .seq (sIR (sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) (.seq (zeroIR (2 ^ ℓ) (flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 bOcc (toWord K) (laneB2 N ℓ B colB str d)) (scanIR ℓ B d))))

def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.BD i) (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) K, Lvm6.X.ldF (Lvm6.XGB.tbD i) (Lvm6.XGB.BD i) (Lvm6.XGB.ht6 i), nr, n,
    Lvm6.XGB.dD i + 3⟩

def gsD : ℕ → List GroupX
  | 0 => [grpD 0 2 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 128 64]
  | 1 => [grpD 1 2 8 4, grpD 1 1 16 8, grpD 1 1 32 16]
  | _ => [grpD 2 2 8 4, grpD 2 2 32 16]

def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (Lvm6.XGB.kapD 1) 4 (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (F.hi 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (Lvm6.XGB.ht6 0) (Lvm6.XGB.wB6 0) (Lvm6.XGB.bfD 0) (F.ch 0)
      (Lvm6.XGB.tbD 0) (Lvm6.XGB.tSD 0), gsD 0, Lvm6.XGB.BD 0, Lvm6.XGB.colBD 0, Lvm6.XGB.strD 0⟩
  | 1 => ⟨trM (Lvm6.XGB.kapD 2) 4 4 (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (F.hi 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.bfD 1)
      (F.ch 1) (Lvm6.XGB.tbD 1) (Lvm6.XGB.tSD 1), gsD 1, Lvm6.XGB.BD 1, Lvm6.XGB.colBD 1, Lvm6.XGB.strD 1⟩
  | _ => ⟨trF (Lvm6.XGB.kapD 2) 4 F.s (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (Lvm6.XGB.ht6 2) (Lvm6.XGB.bfD 2) (F.ch 2) (Lvm6.XGB.tbD 2) (Lvm6.XGB.tSD 2), gsD 2, Lvm6.XGB.BD 2,
      Lvm6.XGB.colBD 2, Lvm6.XGB.strD 2⟩

def levelX (i : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str L.gs))

def descX6 (L : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq (levelX 2 (L 2)) (.seq (levelX 1 (L 1)) (.seq (levelX 0 (L 0)) fin))

def grpB0 (nr n K : ℕ) : GroupX :=
  ⟨sbIR (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tSD 0) K,
    Lvm6.X.ldF (XGB.tbD 0) (XGB.BD 0) (XGB.ht6 0), nr, n, dB 0 + 3⟩

def gsB0 : List GroupX := [grpB0 2 8 4, grpB0 1 16 8, grpB0 1 32 16, grpB0 1 64 32, grpB0 1 128 64]

def LvB (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0MB (XGB.kapD 1) 4 (XGB.colBD 1) (XGB.strD 1) (F.hi 0) (XGB.colBD 0) (XGB.strD 0) (XGB.ht6 0) (XGB.wB6 0)
      (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0), gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩
  | i + 1 => LvD F (i + 1)

def descB (F : FrontA) : XIR := descX6 (LvB F) finXB

def descBcC : XIR := .seq fillIRBC (descB FDep)

end Lvm6.Subfield32.Desc

end ScopeSubfield32Desc

section ScopeCombinedWire
-- Compact verifier dispatch and query bounds.





set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000

namespace Lvm6.CombinedWire

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.Inner4Ary (VInner4Fast guardGate4 VInner4Fast_queries_le_qVlvm)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.Inner4Ary.Node (FInner4Concrete ksRegAffInner4B)

def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
      match expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract shortFrontBytes π.size
        (verifyCompactWith (toVB P17B)
          (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Step-16 `1-SP` verifier** (`0x03`, DIET-Wire v2 + MCHG-Merkle + `DirectDot7`). -/
def VSBcompact : Lvm.T.SProg := Lvm6.CombinedWire.VSBcompactRaw

/-- **The unified 2-format S-proof verifier (`0x03` Step-16 `VSBcompact` + `0x02` Steps `1..15` `VInner4Fast`)**. -/
def VScFinal : Lvm.T.SProg := fun vk c π =>
  if Lvm6.Cert.isB π then VSBcompact vk c π
  else VInner4Fast (guardGate4 FInner4Concrete) vk c π

theorem VScFinal_isB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = true) :
    VScFinal vk c π = VSBcompact vk c π := by
  simp [VScFinal, h]

theorem VScFinal_notB (vk c : Digest) (π : Proof) (h : Lvm6.Cert.isB π = false) :
    VScFinal vk c π = VInner4Fast (guardGate4 FInner4Concrete) vk c π := by
  simp [VScFinal, h]

/-! ## 1. Query caps (`queries_VSBcompact`, `queries_VScFinal`) -/

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((Lvm6.CombinedWire.VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold Lvm6.CombinedWire.VSBcompact Lvm6.CombinedWire.VSBcompactRaw
  generalize (Lvm6.Subfield32.Fast.FBcBDPair phiFastInner4Pair phiFastInner4PairG) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedCB_P17B
            change ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedCB (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

theorem queries_VScFinal (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VScFinal vk c π).queries H).length ≤ qVlvm := by
  unfold VScFinal
  split
  · exact queries_VSBcompact H vk c π
  · exact VInner4Fast_queries_le_qVlvm (guardGate4 FInner4Concrete) H vk c π

end Lvm6.CombinedWire

end ScopeCombinedWire

section ScopeSubfield32Static

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
namespace Lvm6.Subfield32.Static
open Lvm.X Lvm6.FD

def writesB : XIR → Nat → Bool
  | .blk p, i => p.any fun q => q.dst == i
  | .load d _, i | .input d _, i => i == d
  | .store .., i => i == cTmp
  | .out _, _ => false
  | .seq p q, i | .ite _ p q, i => writesB p i || writesB q i
  | .loopK c _ _ p, i => i == c || i == cTmp || writesB p i
  | .loopT c _ _ p, i => i == c || writesB p i

theorem writesB_iff (p : XIR) (i : Nat) : writesB p i = true ↔ Writes p i := by
  induction p <;> simp_all [writesB, Writes, or_assoc]

def wellFormed : XIR → Bool
  | .blk ps => ps.all fun p => decide (4 ≤ p.dst)
  | .load d _ | .input d _ => decide (4 ≤ d)
  | .store a _ => a != cTmp
  | .out _ => true
  | .seq p q | .ite _ p q => wellFormed p && wellFormed q
  | .loopK c n _ b | .loopT c n _ b =>
    decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) && !writesB b c && wellFormed b

theorem wellFormed_iff (p : XIR) : wellFormed p = true ↔ WF p := by
  induction p <;> simp_all [wellFormed, WF, ← writesB_iff, and_assoc]

def fixed : XIR → Bool
  | .seq p q | .ite _ p q => fixed p && fixed q
  | .loopK _ _ _ p => fixed p
  | .loopT .. => false
  | _ => true

theorem fixed_iff (p : XIR) : fixed p = true ↔ NoLoopT p := by
  induction p <;> simp_all [fixed, NoLoopT]

theorem cost_fixed (p : XIR) (t : Nat) (h : NoLoopT p) : cost p t = cost p 0 := by
  induction p <;> simp_all [cost, NoLoopT]

theorem outs_zero (p : XIR) (t : Nat) (h : hasOutF p = false) : outs p t = 0 := by
  induction p <;> simp_all [outs, hasOutF]

end Lvm6.Subfield32.Static

end ScopeSubfield32Static

section ScopeSubfield32GlueXDescBack





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner

section

variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}

theorem descend6_near {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    {Tc : Lvm6.Subfield32.X.CT F m} (hR : Lvm6.Subfield32.X.RepT d Tc P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T) : Lvm6.Subfield32.X.RepT d (Lvm6.Subfield32.X.stepD b N d dom Q (α, β) Tc) T := by
  classical
  obtain ⟨hnd, hlen, hS⟩ := Lvm6.Subfield32.X.agreeS_spec (k := d + 1) (good := Lvm6.Subfield32.X.goodAt d Tc (foldQ dom α β Q)) (dom := dom)
    (w := foldQ dom α β Q) (T := P) (fun i h ↦ by
      have hR' : ∀ u, P u = _ := hR
      simp only [Lvm6.Subfield32.X.goodAt, mem_agree, hR', Lvm6.Subfield32.X.eval_dom hdom, Lvm6.Subfield32.X.wAtN, h, ↓reduceDIte]) (by omega)
  intro v
  obtain ⟨c, hc⟩ := Lvm6.Subfield32.X.exists_novel (by omega) hd (T v) (hT.1 v)
  have hone : ∃ e, ∀ j ∈ Lvm6.Subfield32.X.agreeS ℓ (d + 1) (Lvm6.Subfield32.X.goodAt d Tc (foldQ dom α β Q)), j ≠ e →
      Lvm6.Subfield32.X.wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
    have hl : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1 := hT.2
    have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
        (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ ((agree dom P (foldQ dom α β Q)).filter fun x ↦
          ∃ v, (T v).eval (dom x) ≠ Q v x) → Lvm6.Subfield32.X.wAtN (Q v) j = encN Lvm6.Subfield32.point c j := by
      intro j h hA hb
      have hv : (T v).eval (dom ⟨j, h⟩) = Q v ⟨j, h⟩ := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨hA, v, hne⟩)
      rw [Lvm6.Subfield32.X.wAtN, dite_cond_eq_true (eq_true h), ← hv, hc, Lvm6.Subfield32.X.eval_dom hdom]
    by_cases hne : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hne ⟨_, hm⟩
  have hdec := Lvm6.Subfield32.X.fd1F_correct b hN hN64 hnd hlen (fun j hj ↦ (hS j hj).1) hone
  rw [hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := hdec x (by omega)
  simp only [x.2, ↓reduceDIte] at hx
  simp only [Lvm6.Subfield32.X.stepD, hx]

theorem descD_succ_map {m N d j : ℕ} (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + (j + 1))) (Tc : Lvm6.Subfield32.X.CT F m) :
    Lvm6.Subfield32.X.descD b N d dom (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q Tc =
      Lvm6.Subfield32.X.stepD b N d dom Q ((rs.headD default).α, (rs.headD default).β)
        (Lvm6.Subfield32.X.descD b N d dom j (rs.tail.map fun r ↦ (r.α, r.β))
          (foldQ dom (rs.headD default).α (rs.headD default).β Q) Tc) := by
  cases rs <;> rfl

theorem roundsBackD [Fintype F] [DecidableEq F] {Ar : ℕ → ℕ} {N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (Lvm6.Subfield32.point j)) {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + j)) (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
    ∀ (Tc : Lvm6.Subfield32.X.CT F m) (P : Tup F m), Lvm6.Subfield32.X.RepT d Tc P → DegLE d P →
      aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), Lvm6.Subfield32.X.RepT d (Lvm6.Subfield32.X.descD b N d dom j (rs.map fun r ↦ (r.α, r.β)) Q Tc) T ∧ DegLE d T ∧
        a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, _, Tc, P, hR, hP, hA, hW => ⟨P, hR, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hR₁, hT₁, hA₁, hW₁⟩ := Lvm6.Subfield32.X.roundsBackD hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
      (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
    obtain ⟨T, hN', hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    have h3t := h3 t le_rfl (by omega)
    refine ⟨T, ?_, hN'.1, ?_, hWT⟩
    · rw [Lvm6.Subfield32.X.descD_succ_map]
      exact Lvm6.Subfield32.X.descend6_near b hN hN64 hd hdom hR₁ (by omega) hN'
    · have h1 := card_le_agree_of_nearT dom hN'
      have h2 := ha (Nat.succ_pos j)
      omega

end

end Lvm6.Subfield32.X

namespace Lvm6.Subfield32.Whir
open Lvm6.Whir

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir

open scoped ENNReal

section Ladder

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}

end Ladder

end Lvm6.Subfield32.Whir

end ScopeSubfield32GlueXDescBack

section ScopeSubfield32GlueXDescIR





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem lamOk_of_frame' {N ℓ B : ℕ} {S : List ℕ} {M M' : Mem} (hN64 : N ≤ 64) (hL : Lvm6.Subfield32.FD.LamOk N ℓ B S M)
    (hf : ∀ x, regs ≤ x → x < fdEnd B ℓ → (x < yA B ℓ ∨ Lvm6.FD.tA B ℓ ≤ x) → rd M' x = rd M x)
    (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ) : Lvm6.Subfield32.FD.LamOk N ℓ B S M' := by
  obtain ⟨l1, l2, l3, l4⟩ := hL
  simp only [regs] at hB
  have hNN : N * N ≤ 4096 := by have := Nat.mul_le_mul hN64 hN64; simpa using this
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  refine ⟨fun v hv i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have : N * v + i < 4096 := by
      have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
    rw [← l1 v hv i hi]
    exact rdK_eq (hf _ (by simp only [regs, tbA]; omega) (by simp only [tbA, fdEnd]; omega)
      (Or.inl (by simp only [tbA, yA]; omega)))
  · rw [← l2 i hi]
    exact hf _ (by simp only [regs, sA]; omega) (by simp only [sA, fdEnd]; omega)
      (Or.inl (by simp only [sA, yA]; omega))
  · rw [← l3 i hi]
    exact rdK_eq (hf _ (by simp only [regs, Lvm6.FD.tA]; omega) (by simp only [Lvm6.FD.tA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA]; omega)))
  · rw [← l4 j hj]
    exact rdK_eq (hf _ (by simp only [regs, iA]; omega) (by simp only [iA, fdEnd]; omega)
      (Or.inr (by simp only [Lvm6.FD.tA, iA]; omega)))

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescIR

section ScopeSubfield32GlueXDescBuild





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

theorem allBelow_sbIR (N ℓ B colB str d tS K : ℕ) : AllBelow 248 (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) := by
  have w := allBelow_mono (show 187 ≤ 248 by decide) (Lvm6.Subfield32.Frame.allBelow_wtabNIR N (tbA' B ℓ))
  have f := allBelow_mono (show 187 ≤ 248 by decide) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR N ℓ (tbA' B ℓ))
  refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [sbPro, SOp.dst, Lvm6.X.bT, bU, bBase, bOcc, bQ]), w,
    allBelow_mono (by decide) (allBelow_zeroIR _ _), ⟨by decide, by decide, ?_⟩, ?_⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bU, Lvm6.X.bT, ySr, yStr, yDs]),
      allBelow_mono (by decide) (allBelow_mcpLoop _), allBelow_mono (by decide) (allBelow_zeroIR _ _),
      by simp +decide [AllBelow, Prim.dst, rA0], f,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bF, bR, Lvm6.X.bN2]), ⟨by decide, by decide, ?_⟩,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bQ])⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bv, be, bf]), by simp [AllBelow, cTmp],
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bR, bF])⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, Lvm6.X.bJ, bCnt, Lvm6.X.bS, bDm, bZ0, Lvm6.X.bN2]),
      by decide, by decide, ?_⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bf, bz, Lvm6.X.bl]),
      ⟨⟨by simp [AllBelow, cTmp], allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, Lvm6.X.bS, bCnt])⟩,
        by simp [AllBelow]⟩, allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, Lvm6.X.bJ])⟩

theorem wf_sbIR (N ℓ B colB str d tS K : ℕ) : WF (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) := by
  have nf1 : ¬ Writes (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) Lvm6.X.bC1 :=
    nw_of_allBelow (by decide) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR ..)
  have nm : ∀ n, ¬ Writes (mcpLoop n) Lvm6.X.bC1 := fun n ↦ nw_of_allBelow (by decide) (allBelow_mcpLoop n)
  have nz : ∀ n a, ¬ Writes (zeroIR n a) Lvm6.X.bC1 := fun n a ↦ nw_of_allBelow (by decide) (allBelow_zeroIR n a)
  refine ⟨wf_sIR _ (by simp +decide [sbPro, SOp.Ok, Trk, regs, Lvm6.X.bT, bU, bBase, bOcc, bQ, xR, cOne]),
    Lvm6.Subfield32.Frame.wf_wtabNIR .., wf_zeroIR .., ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩, ?_⟩
  · simp only [Lvm6.Subfield32.Desc.laneB2, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bU, Lvm6.X.bT, ySr, yStr, yDs, Lvm6.X.bC1], nm _, nz _ _,
      by simp +decide [Prim.dst, rA0, Lvm6.X.bC1], nf1, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bF, bR, Lvm6.X.bN2, Lvm6.X.bC1],
      ⟨by decide, by decide, ?_⟩, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bQ, Lvm6.X.bC1]⟩
    simp only [cmpBody, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, Lvm6.X.bC1], by decide,
      by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, Lvm6.X.bC1]⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bU, Lvm6.X.bT, bQ, ySr, yStr, yDs]), wf_mcpLoop _,
      wf_zeroIR .., by simp +decide [WF, Prim.dst, rA0], Lvm6.Subfield32.NTT.wf_fwd2NIR .., wf_sIR _ (by
        simp +decide [SOp.Ok, Trk, regs, bP, bBase, bQ, bF, bR, Lvm6.X.bN2]), ⟨⟨by decide, by decide, by decide⟩,
        by decide, ?_, ?_⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bQ, cOne])⟩
    · simp only [cmpBody, Writes, writes_sIR_iff, not_or]
      refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, Lvm6.X.bC2], by decide,
        by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, Lvm6.X.bC2]⟩
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bv, be, bf, bP, bR, bF]), by simp only [WF]; decide,
        wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bP, bR, bF, bOcc, cOne])⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, Lvm6.X.bJ, bCnt, Lvm6.X.bS, bDm, bZ0, Lvm6.X.bN2]),
      ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
    · simp +decide [scanBody, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, bf, bz, Lvm6.X.bl, Lvm6.X.bS, bCnt, bF, Lvm6.X.bJ,
        Lvm6.X.bC2, cTmp]
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bf, bF, bz, bZ0, Lvm6.X.bl, bCnt, bDm]),
        ⟨⟨by simp only [WF]; decide, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, Lvm6.X.bS, bCnt, cOne])⟩,
          by simp [WF]⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, Lvm6.X.bJ, cOne])⟩

noncomputable def encRow (M : Mem) (N ℓ colB str d q : ℕ) : ℕ → BF64 :=
  fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0)

def GoodB (M : Mem) (N ℓ colB str d tS r j : ℕ) : Prop :=
  ∀ q < tbOcc M tS r, Lvm6.Subfield32.X.encRow M N ℓ colB str d q j = rdK M (tbBase M tS r + q + tbOcc M tS r * j)

noncomputable def sbSpec (M : Mem) (N ℓ colB str d tS r : ℕ) : List ℕ := by
  classical
  exact ((List.range (2 ^ ℓ)).filter fun j ↦ decide (Lvm6.Subfield32.X.GoodB M N ℓ colB str d tS r j)).take (d + 3)

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescBuild

section ScopeSubfield32GlueXDescGood





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

theorem encN_pad (f : ℕ → BF64) {k n : ℕ} (hk : k ≤ n) (hf : ∀ x, k ≤ x → f x = 0) (j : ℕ) :
    encN Lvm6.Subfield32.point (fun x : Fin n ↦ f x) j = encN Lvm6.Subfield32.point (fun x : Fin k ↦ f x) j := by
  simp only [encN]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX Lvm6.Subfield32.point x).eval (Lvm6.Subfield32.point j))) n,
    Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX Lvm6.Subfield32.point x).eval (Lvm6.Subfield32.point j))) k,
    ← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s := Ico k n) (fun x hx ↦ by rw [hf x (Finset.mem_Ico.1 hx).1, zero_mul]), add_zero]

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescGood

section ScopeSubfield32GlueXDescTr





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

def ChainW (M : Mem) (h : ℕ) (hh : h ≤ 64) : (m j : ℕ) → (bf : ℕ → ℕ) → List (E2 × E2) →
    Wd E2 (2 ^ h) (m + j) → Prop
  | m, 0, bf, _, W => HoldsW M (bf 0) h m W
  | m, j + 1, bf, ch, W => HoldsW M (bf 0) h (m + j + 1) W ∧
      Lvm6.Subfield32.X.ChainW M h hh m j (fun k ↦ bf (k + 1)) ch.tail (foldQ (Lvm6.Subfield32.Deployed.domE h hh) (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 W)

theorem foldsIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) (m : ℕ) :
    ∀ (j : ℕ) (bf ch : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St), Inv s.M →
      m + j < 64 →
      (∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size) →
      (∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64) →
      (∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k) →
      (∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k) →
      HoldsW s.M (bf 0) h (m + j) W →
      (∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) →
      Lvm6.Subfield32.X.ChainW (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M h hh m j bf l W ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M ∧
        (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).o = s.o ∧
        (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M.size = s.M.size ∧
        ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
          rd (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M x = rd s.M x
  | 0, bf, ch, l, W, s, hM, _, _, _, _, _, hW, _ => ⟨hW, hM, rfl, rfl, fun _ _ _ ↦ rfl⟩
  | j + 1, bf, ch, l, W, s, hM, hm, hB, hC, hD, hDC, hW, hch => by
    have hs := hM.1
    simp only [regs] at hs
    obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
    obtain ⟨b1, b1', b1s⟩ := hB 1 (by omega)
    rw [bsz_zero] at b0' b0s
    rw [bsz_one] at b1' b1s
    obtain ⟨c0, c0'⟩ := hC 0 (by omega)
    have d01 := hD 0 (by omega) 1 (by omega) (by omega)
    rw [bsz_zero, bsz_one] at d01
    have dc := hDC 0 (by omega) 1 le_rfl (by omega)
    rw [bsz_one] at dc
    obtain ⟨hα, hβ⟩ := hch 0 (by omega)
    rw [← headD_eq_getD] at hα hβ
    
    have H1 := Lvm6.Subfield32.Fold.foldIR_holds I s hM hh (m := m + j) (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc hW hα hβ
    obtain ⟨-, f2, f3, f4⟩ := Lvm6.Subfield32.Fold.foldIR_sem I s hM (h := h) (m := m + j) (inB := bf 0) (outB := bf 1) (chA := ch 0)
      (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc
    have z1 := size_sem I (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s
    simp only [Lvm6.Subfield32.Desc.foldsIR, semXIR_seq]
    generalize semXIR I (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s = s1 at H1 f2 f3 f4 z1
    
    obtain ⟨g1, g2, g3, g4, g5⟩ := Lvm6.Subfield32.X.foldsIR_sem I hh m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) l.tail _ s1 f3
      (by omega)
      (fun k hk ↦ by
        obtain ⟨x1, x2, x3⟩ := hB (k + 1) (by omega)
        rw [bsz_succ] at x2 x3
        exact ⟨x1, x2, by rw [z1]; exact x3⟩)
      (fun k hk ↦ hC (k + 1) (by omega))
      (fun k hk k' hk' hne ↦ by
        have := hD (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ, bsz_succ] at this)
      (fun k hk k' hk1 hk' ↦ by
        have := hDC (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ] at this)
      H1
      (fun k hk ↦ by
        obtain ⟨e1, e2⟩ := hch (k + 1) (by omega)
        have hd := hDC (k + 1) (by omega) 1 le_rfl (by omega)
        rw [bsz_one] at hd
        obtain ⟨x1, -⟩ := hC (k + 1) (by omega)
        simp only [regs] at x1
        rw [getD_tail']
        refine ⟨(rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e1,
          (rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e2⟩)
    have hfr : ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j + 1 → x < bf k ∨ bf k + bsz h m (j + 1) k ≤ x) →
        rd (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M x = rd s.M x := by
      intro x hx hk
      rw [g5 x hx (fun k h1 h2 ↦ by have := hk (k + 1) (by omega) (by omega); rwa [bsz_succ] at this)]
      have := hk 1 le_rfl (by omega)
      rw [bsz_one] at this
      exact f2 x hx this
    have e2 : 2 ^ (h + (m + (j + 1))) = 2 * 2 ^ (h + (m + j)) := by
      rw [show h + (m + (j + 1)) = h + (m + j) + 1 by omega, pow_succ]; ring
    have hc : Lvm6.Subfield32.X.ChainW (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M h hh m (j + 1) bf l
        W := by
      rw [Lvm6.Subfield32.X.ChainW]
      refine ⟨hW.of_frame fun x h1 h2 ↦ hfr x (by simp only [regs] at b0 ⊢; omega) fun k hk1 hk2 ↦ ?_, g1⟩
      have := hD 0 (by omega) k (by omega) (by omega)
      rw [bsz_zero] at this
      rw [e2] at h2
      omega
    exact ⟨hc, g2, g3.trans f4, g4.trans (by rw [z1]), hfr⟩



 def tA : ℕ := 236
 def tV : ℕ := 237

theorem trIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St) (hM : Inv s.M) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.trIR h m j bf ch tb tS) s
    Lvm6.Subfield32.X.ChainW s'.M h hh m j bf l W ∧ TabW s'.M j m tb tS bf j ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
        (x < tb ∨ tb + 2 * j ≤ x) → (x < tS ∨ tS + 2 * j ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  obtain ⟨a1, a2, a3, a4, a5⟩ := Lvm6.Subfield32.X.foldsIR_sem I hh m j bf ch l W s hM hm hB hC hD hDC hW hch
  simp only [s', Lvm6.Subfield32.Desc.trIR, semXIR_seq]
  generalize semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s = s1 at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4, b5⟩ := tabsIR_sem I (m := m) (bf := bf) htb htS hd h64 h64' j le_rfl s1 a2
    (by rw [a4]; exact hs1) (by rw [a4]; exact hs2)
  refine ⟨?_, b1, b2, b4.trans a3, b3.trans a4, fun x hx hk h1 h2 ↦ by rw [b5 x hx h1 h2, a5 x hx hk]⟩
  
  have keep : ∀ (j' : ℕ) (bf' : ℕ → ℕ) (l' : List (E2 × E2)) (W' : Wd E2 (2 ^ h) (m + j')),
      (∀ k ≤ j', ∀ x, bf' k ≤ x → x < bf' k + bsz h m j' k →
        rd (semXIR I (tabsIR j m tb tS bf j) s1).M x = rd s1.M x) →
      Lvm6.Subfield32.X.ChainW s1.M h hh m j' bf' l' W' → Lvm6.Subfield32.X.ChainW (semXIR I (tabsIR j m tb tS bf j) s1).M h hh m j' bf' l' W' := by
    intro j'
    induction j' with
    | zero =>
      intro bf' l' W' hk hc
      rw [Lvm6.Subfield32.X.ChainW] at hc ⊢
      exact HoldsW.of_frame hc fun x h1 h2 ↦ hk 0 le_rfl x h1 (by simpa [bsz] using h2)
    | succ j' ih =>
      intro bf' l' W' hk hc
      rw [Lvm6.Subfield32.X.ChainW] at hc ⊢
      refine ⟨HoldsW.of_frame hc.1 fun x h1 h2 ↦ hk 0 (by omega) x h1 ?_, ih _ _ _ (fun k hk' x h1 h2 ↦
        hk (k + 1) (by omega) x h1 (by rwa [bsz_succ])) hc.2⟩
      rw [bsz_zero]; rw [show h + (m + j' + 1) = h + (m + j') + 1 by omega, pow_succ] at h2; omega
  refine keep j bf l W (fun k hk x h1 h2 ↦ b5 x ?_ ?_ ?_) a1
  · have := (hB k hk).1; simp only [regs] at this ⊢; omega
  · have := (hDT k hk).1; omega
  · have := (hDT k hk).2; omega

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescTr

section ScopeSubfield32GlueXIndChain






set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open scoped ENNReal

def RepAt (M : Mem) (L : LevelX) (d n : ℕ) {m : ℕ} (U : Tup E2 m) : Prop :=
  ∃ Tc : Lvm6.Subfield32.X.CT E2 m, Lvm6.Subfield32.X.RepT d Tc U ∧ ColsRepN d n (fun q x ↦ rdK M (L.colB + L.str * q + x)) Tc

section Steps

variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}

end Steps

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXIndChain

section ScopeSubfield32GlueXGlueRep





set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Polynomial Finset LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Whir Lvm.X

theorem rep_sum_novelF {m d : ℕ} {Tc : Lvm6.Subfield32.X.CT E2 m} {T : Tup E2 m} (hR : Lvm6.Subfield32.X.RepT d Tc T) (u : Fin m → Bool)
    (hd : d + 1 ≤ 2 ^ 64) :
    T u = ∑ x ∈ range (d + 1), C (Tc u x) * Lvm6.Subfield32.Deployed.novelF x := by
  have hR' : ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X]) := hR
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (Tc u x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X])) (d + 1)]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) hd)]

theorem lowMsg_rep {m κ' ℓ' : ℕ} {Tc : Lvm6.Subfield32.X.CT E2 m} {U : Tup E2 m} (hκ : κ' < 64) (hℓ : ℓ' ≤ 2 ^ κ')
    (hR : Lvm6.Subfield32.X.RepT (2 ^ κ' - 1 + ℓ') Tc U) (u : Fin m → Bool) (v : Fin κ' → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF κ' (U u) v = Tc u (bitsToNat v) := by
  have h1 : 1 ≤ 2 ^ κ' := Nat.one_le_two_pow
  have h64 : 2 ^ κ' + ℓ' ≤ 2 ^ 64 := by
    have : 2 ^ κ' ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [Lvm6.Subfield32.X.rep_sum_novelF hR u (by omega), show 2 ^ κ' - 1 + ℓ' + 1 = 2 ^ κ' + ℓ' by omega,
    Lvm6.Subfield32.X.lowMsgF_sum_novelF hκ hℓ]

theorem msgPolyF_eq_sum (κ : ℕ) (c : ℕ → E2) :
    Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) = ∑ x ∈ range (2 ^ κ), C (c x) * Lvm6.Subfield32.Deployed.novelF x := by
  show ∑ v, c (bitsToNat v) • Lvm6.Subfield32.Deployed.novelF (bitsToNat v) = _
  rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Subfield32.Deployed.novelF x : E2[X])),
    ← (bitsEquiv κ).sum_comp]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]

theorem highF_eq_sum {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) :
    Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) =
      ∑ s ∈ range ℓ, C (c (2 ^ κ + s)) * Lvm6.Subfield32.Deployed.novelF (2 ^ κ + s) := by
  rw [Lvm6.Subfield32.Deployed.highF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.1 hs
  have e : (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)).getD s 0 = c (2 ^ κ + s) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hs'), List.getElem_ofFn]
  rw [e, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.X.novel_two_pow_add hκ (by omega), Polynomial.map_mul, Lvm6.Subfield32.Deployed.vanNF]
  ring

theorem highF_take (κ ℓ : ℕ) (hi : List E2) :
    Lvm6.Subfield32.Deployed.highF κ ℓ hi = Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) := by
  unfold Lvm6.Subfield32.Deployed.highF
  refine congrArg (Lvm6.Subfield32.Deployed.vanNF κ * ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
  have hs' := mem_range.1 hs
  rw [List.getD_eq_getElem (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) 0 (by simpa using hs'), List.getElem_ofFn]

theorem msg_high_rep {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) (hi : List E2)
    (hc : ∀ s < ℓ, c (2 ^ κ + s) = hi.getD s 0) :
    Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) + Lvm6.Subfield32.Deployed.highF κ ℓ hi =
      ∑ x : Fin (2 ^ κ - 1 + ℓ + 1), C (c x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X]) := by
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h64 : 2 ^ κ + ℓ ≤ 2 ^ 64 := by
    have : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (c x) * (Lvm.Nb.novM Lvm6.Subfield32.point x : E2[X])) (2 ^ κ - 1 + ℓ + 1),
    show 2 ^ κ - 1 + ℓ + 1 = 2 ^ κ + ℓ by omega, Finset.sum_range_add, Lvm6.Subfield32.X.msgPolyF_eq_sum]
  have hhi : Lvm6.Subfield32.Deployed.highF κ ℓ hi = Lvm6.Subfield32.Deployed.highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) := by
    rw [Lvm6.Subfield32.X.highF_take]; exact congrArg (Lvm6.Subfield32.Deployed.highF κ ℓ) (List.ofFn_inj.2 (funext fun s ↦ (hc s s.isLt).symm))
  rw [hhi, Lvm6.Subfield32.X.highF_eq_sum hκ hℓ]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) (by omega))]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (by have := mem_range.1 hx; omega)]

theorem rep_fpoly {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (s : List E2) :
    Lvm6.Subfield32.X.RepT (2 ^ κ - 1 + ℓ) (fun _ x ↦ s.getD x 0) (Lvm6.Subfield32.Deployed.fpolyE κ ℓ s) := by
  intro u
  show Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ s.getD (bitsToNat v) 0) + Lvm6.Subfield32.Deployed.highF κ ℓ (s.drop (2 ^ κ)) = _
  exact Lvm6.Subfield32.X.msg_high_rep hκ hℓ (fun x ↦ s.getD x 0) _ fun j _ ↦ by simp [List.getD_eq_getElem?_getD]

theorem rep_cand {ko ℓ h κ' ℓ' h' kq t c : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hℓκ : ℓ ≤ 2 ^ (ko + 1)) (hℓ'κ : ℓ' ≤ 2 ^ κ') {Tc : Lvm6.Subfield32.X.CT E2 (0 + ℓ')} {U : Tup E2 (0 + ℓ')}
    (hR : Lvm6.Subfield32.X.RepT (2 ^ κ' - 1 + ℓ') Tc U) (hi : List E2) :
    Lvm6.Subfield32.X.RepT (2 ^ (ko + 1) - 1 + ℓ) (candC (ko + 1) Tc hi)
      ((Lvm6.Subfield32.Deployed.tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht).cand hi U) := by
  intro u
  show Lvm6.Subfield32.Deployed.msgPolyF (ko + 1) (Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U) + Lvm6.Subfield32.Deployed.highF (ko + 1) ℓ hi = _
  have hk : Lvm6.Subfield32.Deployed.keyE κ' ℓ' ko hκ U = fun v ↦ candC (ko + 1) Tc hi u (bitsToNat v) := by
    funext w
    have hlt := bitsToNat_lt w
    have hsplit := bitsToNat_split (fun i : Fin (0 + ℓ' + κ') ↦ w (Fin.cast hκ i))
    rw [bitsToNat_cast hκ w] at hsplit
    have hlane : Lvm6.X.laneOf (0 + ℓ') (bitsToNat w) = fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))) := by
      funext j
      rw [Lvm6.X.laneOf, finSumFinEquiv_apply_left, finCongr_apply]
      exact testBit_bitsToNat w (Fin.cast hκ (Fin.castAdd κ' j))
    have hlow : bitsToNat w / 2 ^ (0 + ℓ') =
        bitsToNat fun j : Fin κ' ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j))) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitsToNat_lt _), zero_add]
      rfl
    simp only [candC, hlt, ↓reduceIte, hlane, hlow]
    exact Lvm6.Subfield32.X.lowMsg_rep (by omega) hℓ'κ hR _ _
  rw [hk]
  exact Lvm6.Subfield32.X.msg_high_rep hko hℓκ (candC (ko + 1) Tc hi u) hi fun s hs ↦ by
    simp only [candC, show ¬ 2 ^ (ko + 1) + s < 2 ^ (ko + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXGlueRep

section ScopeSubfield32GlueXBExp






set_option autoImplicit false
set_option maxRecDepth 8000

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

open Lvm6.X

attribute [local irreducible] entryK storeM

theorem expIR_holdsB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6
      (fun u p ↦ Lvm6.Subfield32.Deployed.laneVal true (row p) (bitsToNat u)) := by
  obtain ⟨-, -, hv, -⟩ := expIRB_sem I s hM hb hb2 hbuf hbuf2 hsz hdis
  intro p u
  dsimp only
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  obtain ⟨e0, e1⟩ := hv p p.2 (bitsToNat u) hu
  have ea : buf + 2 * ((p : ℕ) * 2 ^ 6 + bitsToNat u) = buf + 2 * (64 * p + bitsToNat u) := by ring
  rw [rdE2, ea, Lvm6.Subfield32.Deployed.laneVal, ite_eq_left rfl, QuadraticAlgebra.algebraMap_eq]
  have hr := hrow p p.2 (31 - bitsToNat u / 2) (by omega)
  have hwd : (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat =
      ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.toNat := by
    rw [← hr]; unfold rdK wK; simp [BF64.toBitVec_ofBitVec]
  have hkdiv : (63 - bitsToNat u) / 2 = 31 - bitsToNat u / 2 := by omega
  have hlt64 : ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.toNat < 2 ^ 64 :=
    ((row p).getD (31 - bitsToNat u / 2) 0).toBitVec.isLt
  have hbits : (if bitsToNat u % 2 = 0
        then (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat / 2 ^ 32
        else (rd s.M (base + 32 * (p : ℕ) + (31 - bitsToNat u / 2))).toNat % 2 ^ 32) =
      Lvm6.Subfield32.Deployed.lane32Bits (row p) (bitsToNat u) := by
    unfold Lvm6.Subfield32.Deployed.lane32Bits
    dsimp only
    rw [hkdiv, hwd]
    by_cases hpar : bitsToNat u % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right hpar, ite_eq_left (by omega)]
  rw [hbits] at e0
  show (⟨rdK (semXIR I (expIRB h base buf) s).M (buf + 2 * (64 * (p : ℕ) + bitsToNat u)),
         rdK (semXIR I (expIRB h base buf) s).M (buf + 2 * (64 * (p : ℕ) + bitsToNat u) + 1)⟩ : E2) =
       ⟨Lvm6.Subfield32.point (Lvm6.Subfield32.Deployed.lane32Bits (row p) (bitsToNat u)), 0⟩
  simp only [rdK, e0, e1]
  rfl

theorem expIR_holds_wordEB (I : Array Word) (s : St) (hM : Inv s.M) {h base buf : ℕ} (hb : regs ≤ base)
    (hb2 : base + 32 * 2 ^ h < 2 ^ 64) (hbuf : regs ≤ buf) (hbuf2 : buf + 128 * 2 ^ h < 2 ^ 64)
    (hsz : buf + 128 * 2 ^ h ≤ s.M.size) (hdis : base + 32 * 2 ^ h ≤ buf ∨ buf + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = row p) :
    HoldsW (semXIR I (expIRB h base buf) s).M buf h 6 (Lvm6.Subfield32.Deployed.wordE true 0 6 h cs) := by
  have H := Lvm6.Subfield32.XB.expIR_holdsB I s hM hb hb2 hbuf hbuf2 hsz hdis row hrow
  intro p u
  rw [H p u, Lvm6.Subfield32.Deployed.wordE, hc]
  dsimp only
  rw [hc1, Nat.mod_eq_of_lt p.2, hcr p p.2]
  rfl

end Lvm6.Subfield32.XB

end ScopeSubfield32GlueXBExp

section ScopeSubfield32GlueXDescLoop






set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem lanesX_sem (I : Array Word) {N ℓ B colB str n r : ℕ} {S : List ℕ} (ld : XIR) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * n < 2 ^ 64)
    (hw : WF ld) (hl : AllBelow rRd ld)
    (hld : ∀ q < n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const Lvm6.X.rLn (toWord q)]) ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hL : Lvm6.Subfield32.FD.LamOk N ℓ B S s.M) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * n ≤ s.M.size) (hR : rd s.M rRd = toWord r) (hQ : rd s.M Lvm6.X.rLn = toWord 0)
    (hD : rd s.M rDs = toWord colB) (hK : rd s.M rSt = toWord str) (hn : rd s.M nLn = toWord n) :
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M (colB + str * q + x) =
        Lvm6.Subfield32.FD.fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M ∧ (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).o = s.o ∧
      (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M.size = s.M.size ∧
      Lvm6.Subfield32.FD.LamOk N ℓ B S (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M ∧
      rd (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M rRd = toWord r ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) →
        rd (semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B ld n) s).M x = rd s.M x := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  have eT : Lvm6.FD.tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : n ≤ str * n := Nat.le_mul_of_pos_left n (by omega)
  have hn64 : n < 2 ^ 64 := by omega
  let P : ℕ → St → Prop := fun j s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧ Lvm6.Subfield32.FD.LamOk N ℓ B S s'.M ∧
    rd s'.M rRd = toWord r ∧ rd s'.M Lvm6.X.rLn = toWord j ∧ rd s'.M rDs = toWord (colB + str * j) ∧
    rd s'.M rSt = toWord str ∧
    (∀ q < j, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = Lvm6.Subfield32.FD.fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * j ≤ x) → rd s'.M x = rd s.M x
  have hE : ∀ x, x ≠ cLn → x ≠ cTmp → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cLn nLn (toWord n) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), size_entryK .., rfl,
      Lvm6.Subfield32.X.lamOk_of_frame' hN64 hL (fun x hx _ _ ↦ hEr x hx) hB hm, ?_, ?_, ?_, ?_,
      fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun x hx _ ↦ hEr x hx⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), hR]
    · rw [hE Lvm6.X.rLn (by decide) (by decide), hQ]
    · rw [hE rDs (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE rSt (by decide) (by decide), hK]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS cLn (semXIR I (Lvm6.Subfield32.Desc.laneX N ℓ S.length B ld) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have hsj : colB + str * j + str ≤ colB + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by omega); rw [Nat.mul_succ] at this; omega
    have h0' : ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x := fun x hx hxB ↦ by
      rw [i10 x hx (Or.inl hxB), h0 x hx hxB]
    simp only [Lvm6.Subfield32.Desc.laneX, semXIR_seq]
    
    obtain ⟨a1, a2, a3, a4⟩ := hld j hj s' i1 (by omega) h0'
    rw [sem_setRQ I ld s' i5 i6] at a1 a2 a3 a4
    have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I ld s').M x = rd s'.M x := fun x h1 h2 ↦
      rd_low I hw hl s' i1 h1 h2
    have z1 := size_sem I ld s'
    have L1 : Lvm6.Subfield32.FD.LamOk N ℓ B S (semXIR I ld s').M := Lvm6.Subfield32.X.lamOk_of_frame' hN64 i4
      (fun x hx _ hx' ↦ a4 x hx (by omega)) hB hm
    generalize semXIR I ld s' = s1 at a1 a2 a3 a4 r1 z1 L1
    
    obtain ⟨b1, b2, b3, b4⟩ := Lvm6.Subfield32.FD.laneIR_sem I s1 a2 (y := ys j) hN hN64 hB (by omega) (by omega) hm hSn L1 a1
    have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (Lvm6.Subfield32.FD.laneIR N ℓ S.length B) s1).M x = rd s1.M x :=
      fun x h1 h2 ↦ frame I _ s1 (Lvm6.Subfield32.Frame.wf_laneIR ..) a2 x h2 (Lvm6.Subfield32.Frame.nw_laneIR _ _ _ _ (by simp only [rRd] at h1; omega))
    have z2 := size_sem I (Lvm6.Subfield32.FD.laneIR N ℓ S.length B) s1
    generalize semXIR I (Lvm6.Subfield32.FD.laneIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 r2 z2
    
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cpyX_sem I s2 b2 (ℓ := ℓ) (B := B) (d := colB + str * j) (k := str)
      (j := j) hB (by omega) (by omega) hstr (by omega)
      (by rw [r2 rDs (by decide) (by decide), r1 rDs (by decide) (by decide), i7])
      (by rw [r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8])
      (by rw [r2 Lvm6.X.rLn (by decide) (by decide), r1 Lvm6.X.rLn (by decide) (by decide), i6])
    have z3 := size_sem I (cpyX ℓ B) s2
    generalize semXIR I (cpyX ℓ B) s2 = s3 at c1 c2 c3 c4 c5 c6 c7 z3
    have dS : ∀ x, x ≠ cLn → rd (decS cLn s3).M x = rd s3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have e1 : str * (j + 1) = str * j + str := Nat.mul_succ str j
    refine ⟨inv_decS c3 (by decide), by rw [size_decS]; omega, c4.trans (b3.trans (a3.trans i3)),
      Lvm6.Subfield32.X.lamOk_of_frame' hN64 L1 (fun x hx hxE hx' ↦ by
        rw [dS x (ne_of_regs hx (by decide)), c2 x hx (Or.inl (by omega)), b4 x hx (by omega)]) hB hm,
      ?_, ?_, ?_, ?_, fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [dS rRd (by decide), c7 rRd (by decide) (by decide) (by decide) (by decide),
        r2 rRd (by decide) (by decide), r1 rRd (by decide) (by decide), i5]
    · rw [dS Lvm6.X.rLn (by decide), c6]
    · rw [dS rDs (by decide), c5, e1, Nat.add_assoc]
    · rw [dS rSt (by decide), c7 rSt (by decide) (by decide) (by decide) (by decide),
        r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8]
    · by_cases hqj : q = j
      · subst hqj
        rw [← b1 x hx]
        exact rdK_eq ((dS _ (ne_of_regs (by simp only [regs]; omega) (by decide))).trans (c1 x hx))
      · have hq' : q < j := by omega
        have hlt : colB + str * q + x < colB + str * j := by
          have := Nat.mul_le_mul_left str (show q + 1 ≤ j by omega); rw [Nat.mul_succ] at this; omega
        rw [← i9 q hq' x hx]
        refine rdK_eq ?_
        have hx0 : regs ≤ colB + str * q + x := by simp only [regs]; omega
        rw [dS _ (ne_of_regs hx0 (by decide)), c2 _ hx0 (Or.inl hlt), b4 _ hx0 (by omega), a4 _ hx0 (by omega)]
    · rw [e1] at hx'
      rw [dS x (ne_of_regs hx (by decide)), c2 x hx (by omega), b4 x hx (by omega), a4 x hx (by omega),
        i10 x hx (by omega)]
  have hfin := loopK_run I (Lvm6.Subfield32.Desc.laneX N ℓ S.length B ld) P s hM (by decide : 4 < cLn) (by decide : cLn < regs)
    (by decide : nLn ≠ cLn) hn hn64 hP0 hstep
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, f9, f10⟩ := hfin
  exact ⟨f9, f1, f3, f2, f4, f5, f10⟩

def RoundPost (N ℓ B colB str n : ℕ) (S : List ℕ) (ys : ℕ → ℕ → BF64) (s s' : St) : Prop :=
  Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = Lvm6.Subfield32.FD.fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) → rd s'.M x = rd s.M x

theorem roundL_sem (I : Array Word) {N ℓ B colB str r : ℕ} (g : GroupX) {S : List ℕ} {Pre : St → Prop}
    (M₀ : Mem) (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64)
    (hmS : S.length = g.m) (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld)
    (hsb : SbOkW I g.sb B ℓ S Pre)
    (hld : ∀ q < g.n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const Lvm6.X.rLn (toWord q)]) g.ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hP : Pre s) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * g.n ≤ s.M.size) (hR : rd s.M rRd = toWord r) :
    Lvm6.Subfield32.X.RoundPost N ℓ B colB str g.n S ys s (semXIR I (Lvm6.Subfield32.Desc.roundL N ℓ B colB str g) s) ∧
      rd (semXIR I (Lvm6.Subfield32.Desc.roundL N ℓ B colB str g) s).M rRd = toWord (r + 1) := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  have eT : Lvm6.FD.tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : g.n ≤ str * g.n := Nat.le_mul_of_pos_left g.n (by omega)
  rw [Lvm6.Subfield32.Desc.roundL, ← hmS, semXIR_seq]
  
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM (by omega)
  have z1 := size_sem I g.sb s
  have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I g.sb s).M x = rd s.M x := fun x h1 h2 ↦
    rd_low I hsw hsl s hM h1 h2
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I g.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  generalize semXIR I g.sb s = s1 at a1 a2 a3 a4 z1 r1 h01
  rw [semXIR_seq]
  
  obtain ⟨b1, b2, b3, b4⟩ := Lvm6.Subfield32.FD.lamIR_sem I s1 a2 hN hN64 hB (by omega) (by omega) hm hSn a1
  have z2 := size_sem I (Lvm6.Subfield32.FD.lamIR N ℓ S.length B) s1
  have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (Lvm6.Subfield32.FD.lamIR N ℓ S.length B) s1).M x = rd s1.M x :=
    fun x h1 h2 ↦ frame I _ s1 (Lvm6.Subfield32.Frame.wf_lamIR ..) a2 x h2 (Lvm6.Subfield32.Frame.nw_lamIR _ _ _ _ (by simp only [rRd] at h1; omega))
  have h02 : ∀ x, regs ≤ x → x < B → rd (semXIR I (Lvm6.Subfield32.FD.lamIR N ℓ S.length B) s1).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [b4 x hx (Or.inl hxB), h01 x hx hxB]
  generalize semXIR I (Lvm6.Subfield32.FD.lamIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 z2 r2 h02
  rw [semXIR_seq]
  
  have hs2 : 256 ≤ s2.M.size := by have := b2.1; simpa only [regs] using this
  have w3 : WF (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str), .const nLn (toWord g.n)]) :=
    by simp +decide [WF, Prim.dst, Lvm6.X.rLn, rDs, rSt, nLn]
  have hM3 := inv_sem I w3 b2
  have z3 := size_sem I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2
  have v3 : rd (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M Lvm6.X.rLn = toWord 0 ∧
      rd (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rDs = toWord colB ∧
      rd (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rSt = toWord str ∧
      rd (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M nLn = toWord g.n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, Lvm6.X.rLn, rDs, rSt, nLn]; omega)) only [rd_set_self,
      rd_set_ne] <;> rfl
  have k3 : ∀ x, (x = rRd ∨ regs ≤ x) → rd (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB),
      .const rSt (toWord str), .const nLn (toWord g.n)]) s2).M x = rd s2.M x := fun x hx ↦ by
    refine rd_blk_of_not_dst I _ s2 ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;> rcases hx with rfl | hx <;>
      first | decide | (simp only [regs, Lvm6.X.rLn, rDs, rSt, nLn] at hx ⊢; omega)
  have o3 : (semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2).o = s2.o := rfl
  generalize semXIR I (.blk [.const Lvm6.X.rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2 = s3 at hM3 z3 v3 k3 o3
  have L3 : Lvm6.Subfield32.FD.LamOk N ℓ B S s3.M := Lvm6.Subfield32.X.lamOk_of_frame' hN64 b1 (fun x hx _ _ ↦ k3 x (Or.inr hx)) hB hm
  rw [semXIR_seq]
  
  obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := Lvm6.Subfield32.X.lanesX_sem I g.ld M₀ ys hN hN64 hB hm hSn hcol hstr h64 hw hl hld s3 hM3
    L3 (fun x hx hxB ↦ by rw [k3 x (Or.inr hx), h02 x hx hxB]) (by omega)
    (by rw [k3 rRd (Or.inl rfl), r2 rRd le_rfl (by decide), r1 rRd le_rfl (by decide), hR]) v3.1 v3.2.1 v3.2.2.1
    v3.2.2.2
  generalize semXIR I (Lvm6.Subfield32.Desc.lanesX N ℓ S.length B g.ld g.n) s3 = s4 at c1 c2 c3 c4 c6 c7
  
  have h1 : rd s4.M cOne = 1 := c2.2 0 (by decide)
  have kb : ∀ x, regs ≤ x → rd (semXIR I (.blk [.op .add rRd rRd cOne]) s4).M x = rd s4.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s4 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  refine ⟨⟨inv_sem I (P := .blk [.op .add rRd rRd cOne]) (by simp +decide [WF, Prim.dst, rRd]) c2,
    by rw [size_sem]; omega, c3.trans (o3.trans (b3.trans a3)), fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩, ?_⟩
  · rw [← c1 q hq x hx]
    exact rdK_eq (kb _ (by simp only [regs]; omega))
  · rw [kb x hx, c7 x hx hx', k3 x (Or.inr hx), b4 x hx (by omega), a4 x hx (by omega)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega), h1, c6, add_one_toWord]

theorem groupX_sem (I : Array Word) {N ℓ B colB str r0 : ℕ} (g : GroupX) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64) (hr64 : r0 + g.nr < 2 ^ 64)
    (hmS : ∀ j < g.nr, (Ss j).length = g.m) (hm : g.m ≤ 2 ^ ℓ) (hSn : ∀ j < g.nr, ∀ x ∈ Ss j, x < 2 ^ ℓ)
    (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld) (hQ : ∀ j, HeapPred (Q j))
    (hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss j) (fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)))
    (hld : ∀ j < g.nr, ∀ q < g.n,
      LoadOkB I (.seq (.blk [.const rRd (toWord (r0 + j)), .const Lvm6.X.rLn (toWord q)]) g.ld) ℓ B M₀ (ys j q))
    (hstep : ∀ j < g.nr, ∀ s s', Q j s → Lvm6.Subfield32.X.RoundPost N ℓ B colB str g.n (Ss j) (ys j) s s' → Q (j + 1) s')
    (s : St) (hM : Inv s.M) (hQ0 : Q 0 s) (hR : rd s.M rRd = toWord r0)
    (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) (hsz : colB + str * g.n ≤ s.M.size) :
    Q g.nr (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s) ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s).o = s.o ∧
      (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s).M.size = s.M.size ∧
      rd (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s).M rRd = toWord (r0 + g.nr) ∧
      ∀ x, regs ≤ x → x < B → rd (semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s).M x = rd M₀ x := by
  have hs := hM.1
  simp only [regs] at hs
  rw [Lvm6.Subfield32.Desc.groupX, semXIR_seq]
  have w0 : WF (.blk [.const nRd (toWord g.nr)]) := by simp +decide [WF, Prim.dst, nRd]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const nRd (toWord g.nr)]) s
  have v0 : rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M nRd = toWord g.nr := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [nRd]; omega)]
  have k0 : ∀ x, x ≠ nRd → rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M x = rd s.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact Ne.symm hx)
  have Q0 : Q 0 (semXIR I (.blk [.const nRd (toWord g.nr)]) s) :=
    hQ 0 s _ z0 rfl (fun x hx ↦ k0 x (ne_of_regs hx (by decide))) hQ0
  have o0 : (semXIR I (.blk [.const nRd (toWord g.nr)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const nRd (toWord g.nr)]) s = s0 at hM0 z0 v0 k0 Q0 o0
  let P : ℕ → St → Prop := fun j s' ↦ Q j s' ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    rd s'.M rRd = toWord (r0 + j) ∧ ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x
  have hE : ∀ x, x ≠ cRd → x ≠ cTmp → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cRd nRd (toWord g.nr) s0.M, s0.o⟩ := by
    refine ⟨hQ 0 s0 _ (size_entryK ..) rfl hEr Q0, inv_entryK hM0 (by decide), o0, (size_entryK ..).trans z0,
      ?_, fun x hx hxB ↦ ?_⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), k0 rRd (by decide), hR, Nat.add_zero]
    · rw [hEr x hx, k0 x (ne_of_regs hx (by decide)), h0 x hx hxB]
  have hstep' : ∀ j s', j < g.nr → P j s' →
      P (j + 1) (decS cRd (semXIR I (Lvm6.Subfield32.Desc.roundL N ℓ B colB str g) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    obtain ⟨⟨p1, p2, p3, p4, p5⟩, p6⟩ := Lvm6.Subfield32.X.roundL_sem I g (S := Ss j)
      (Pre := fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)) M₀ (ys j) hN hN64 hB (by rw [hmS j hj]; exact hm)
      (hSn j hj) hcol hstr h64 (hmS j hj) hsw hsl hw hl (hsb j hj) (hld j hj) s' i2 ⟨i1, i5⟩ i6
      (by omega) i5
    have q1 := hstep j hj s' _ i1 ⟨p1, p2, p3, p4, p5⟩
    generalize semXIR I (Lvm6.Subfield32.Desc.roundL N ℓ B colB str g) s' = s'' at p1 p2 p3 p4 p5 p6 q1
    have dS : ∀ x, x ≠ cRd → rd (decS cRd s'').M x = rd s''.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    refine ⟨hQ (j + 1) s'' _ (size_decS ..) rfl (fun x hx ↦ dS x (ne_of_regs hx (by decide))) q1,
      inv_decS p1 (by decide), p3.trans i3, by rw [size_decS]; omega, ?_, fun x hx hxB ↦ ?_⟩
    · rw [dS rRd (by decide), p6, Nat.add_assoc]
    · rw [dS x (ne_of_regs hx (by decide)), p5 x hx (Or.inl hxB), i6 x hx hxB]
  have hfin := loopK_run I (Lvm6.Subfield32.Desc.roundL N ℓ B colB str g) P s0 hM0 (by decide : 4 < cRd) (by decide : cRd < regs)
    (by decide : nRd ≠ cRd) v0 (by omega) hP0 hstep'
  exact hfin

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescLoop

section ScopeSubfield32GlueXDescSbL






set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

def TabOk (N B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ v < N, ∀ i < N, rdK M (tbA' B ℓ + N * v + i) = (wRow Lvm6.Subfield32.point N v).getD i 0

def FlagInv (M₀ : Mem) (N ℓ B colB str d tS r q : ℕ) (M : Mem) : Prop :=
  ∀ j < 2 ^ ℓ, (rd M (flA B ℓ + j) = 0 ↔
    ∀ q' < q, Lvm6.Subfield32.X.encRow M₀ N ℓ colB str d q' j = rdK M₀ (tbBase M₀ tS r + q' + tbOcc M₀ tS r * j))

theorem laneB2_eq (N ℓ B colB str d : ℕ) : Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d =
    .seq (sIR (lnPre ℓ B colB str)) (.seq (mcpLoop (d + 1)) (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
      (.seq (SOp.cst rA0 (toWord (rwA B ℓ))).ir (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) (.seq (sIR (cmpPre ℓ B))
      (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) (sIR [.op .add bQ bQ cOne]))))))) := rfl

theorem laneB_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str d tS r q : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ x < d + 1, OutB B ℓ (colB + str * q + x)) (hC2 : colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd s.M bQ = toWord q) (hBa : rd s.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd s.M bOcc = toWord (tbOcc M₀ tS r))
    (hS : SrcEq M₀ B ℓ s.M) (hT : Lvm6.Subfield32.X.TabOk N B ℓ s.M) (hF : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q s.M) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) s
    Inv s'.M ∧ rd s'.M bQ = toWord (q + 1) ∧ rd s'.M bBase = rd s.M bBase ∧
      rd s'.M bOcc = rd s.M bOcc ∧ SrcEq M₀ B ℓ s'.M ∧ Lvm6.Subfield32.X.TabOk N B ℓ s'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (q + 1) s'.M := by
  intro s'
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have ec : q * str + colB = colB + str * q := by ring
  
  obtain ⟨p0, p1, p2, p3⟩ := lnPre_run (ℓ := ℓ) (B := B) (colB := colB) (str := str) (rd s.M) (rd s.M) hQ
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (lnPre ℓ B colB str) s (rd s.M) hM (ok_lnPre ℓ B colB str)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have r1 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ Lvm6.X.bT → rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M x =
      rd s.M x := fun x h1 h2 h3 h4 ↦ by
    rw [a1 x (trkB (by omega) h2), sRun_frame _ _ _ _ (by
      simp only [lnPre, SOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ySr, yStr, yDs]; omega)]
  have y1 : rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M ySr = toWord (colB + str * q) := by
    rw [a1 _ (trkB (by decide) (by decide))]; exact p1.trans (congrArg toWord ec)
  have y2 := (a1 _ (trkB (by decide) (by decide))).trans p2
  have y3 := (a1 _ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (lnPre ℓ B colB str) s
  simp only [s', laneB2_eq, semXIR_seq]
  generalize semXIR I (sIR (lnPre ℓ B colB str)) s = s1 at a1 a2 a3 r1 y1 y2 y3 z1
  
  have hcR : ∀ i < d + 1, regs ≤ colB + str * q + 1 * i ∧
      (colB + str * q + 1 * i < rwA B ℓ ∨ rwA B ℓ + (d + 1) ≤ colB + str * q + 1 * i) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hC i hi
    simp only [regs] at h1 ⊢
    omega
  obtain ⟨b1, b2, b3⟩ := mcpLoop_sem I s1 a3 (n := d + 1) (src := colB + str * q) (str := 1) (dst := rwA B ℓ)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ (hcR i hi).2)
    (fun i hi ↦ (hcR i hi).1) y1 y3 y2
  have z2 := size_sem I (mcpLoop (d + 1)) s1
  generalize semXIR I (mcpLoop (d + 1)) s1 = s2 at b1 b2 b3 z2
  
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 b3 (n := 2 ^ ℓ - (d + 1)) (dst := rwA B ℓ + (d + 1)) (by omega)
    (by simp only [regs]; omega) (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2).M x =
      rd s2.M x := fun x h1 h2 ↦
    keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 b3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2
  generalize semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2 = s3 at c1 c2 c3 k3 z3
  
  obtain ⟨d1, d2, d3, -⟩ := sOp_sem I s3 c3 (.cst rA0 (toWord (rwA B ℓ))) (by simp +decide [SOp.Ok, rA0, regs])
    (rd s3.M) (rd s3.M) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) trivial
  have z4 := size_sem I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3
  generalize semXIR I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3 = s4 at d1 d2 d3 z4
  have k4 : ∀ x, 190 ≤ x → x < 256 → rd s4.M x = rd s3.M x := fun x h1 h2 ↦ by
    rw [d1 x (trkB (by omega) h2)]
    simp only [SOp.step]
    rw [Function.update_apply, if_neg (by simp only [rA0]; omega)]
  have hA0 : rd s4.M rA0 = toWord (rwA B ℓ) := by
    rw [d1 _ (trkB (by decide) (by decide))]
    simp only [SOp.step, Function.update_self]
  
  have h4 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s4.M x = rd s.M x := fun x hx hx' ↦ by
    simp only [regs] at hx
    rw [d2 x (by simp only [regs]; omega), c2 x (by simp only [regs]; omega) (by omega),
      b2 x (keepC_of (by omega)) (by omega), a2 x (by simp only [regs]; omega)]
  have hY : ∀ i < 2 ^ ℓ, rdK s4.M (rwA B ℓ + i) =
      (fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) i := fun i hi ↦ by
    dsimp only
    by_cases hid : i < d + 1
    · rw [if_pos hid]
      obtain ⟨o1, o2⟩ := hC i hid
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), c2 _ (by simp only [regs]; omega) (by omega), b1 i hid,
        a2 _ (by simp only [regs] at o1 ⊢; omega), one_mul, hS _ o1 o2]
    · rw [if_neg hid]
      have e : rwA B ℓ + i = rwA B ℓ + (d + 1) + (i - (d + 1)) := by omega
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), e, c1 _ (by omega)]
      rfl
  
  have hTab4 : ∀ v < N, ∀ i < N, rdK s4.M (tbA' B ℓ + N * v + i) = (wRow Lvm6.Subfield32.point N v).getD i 0 := fun v hv i hi ↦ by
    have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h4 _ (by simp only [regs]; omega) (by omega), this]
  obtain ⟨f1, f2, f3⟩ := Lvm6.Subfield32.NTT.fwd2NIR_sem I s4 d3 hN (A := rwA B ℓ) (tb := tbA' B ℓ)
    (Y := fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) hℓN (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega) (Or.inr (by omega))
    hA0 hTab4 hY
  have k5 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4).M x = rd s4.M x := fun x h1 h2 ↦
    keepHi I (Lvm6.Subfield32.NTT.wf_fwd2NIR ..) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR ..) s4 d3 h1 h2
  have z5 := size_sem I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4
  generalize semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4 = s5 at f1 f2 f3 k5 z5
  
  have g5 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ Lvm6.X.bT → rd s5.M x = rd s.M x := fun x h1 h2 h3 h4' ↦ by
    rw [k5 x (by omega) h2, k4 x h1 h2, k3 x (by omega) h2, b2 x (keepC_of (by omega)) (Or.inl (by omega)),
      r1 x h1 h2 h3 h4']
  have q5 : rd s5.M bQ = toWord q := (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hQ
  have ba5 : rd s5.M bBase = toWord (tbBase M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hBa
  have oc5 : rd s5.M bOcc = toWord (tbOcc M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hO
  
  obtain ⟨e0, e1, e2, e3, e4⟩ := cmpPre_run (ℓ := ℓ) (B := B) (rd s5.M) (rd s5.M) q5 ba5
  obtain ⟨m1, m2, m3, -⟩ := sIR_sem I (rd s5.M) (cmpPre ℓ B) s5 (rd s5.M) f3 (ok_cmpPre ℓ B) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) e0
  have z6 := size_sIR I (cmpPre ℓ B) s5
  have r6 : ∀ x, x = bQ ∨ x = bBase ∨ x = bOcc → rd (semXIR I (sIR (cmpPre ℓ B)) s5).M x = rd s5.M x :=
    fun x hx ↦ by
      rw [m1 x (by rcases hx with rfl | rfl | rfl <;> exact trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by
        rcases hx with rfl | rfl | rfl <;> simp +decide [cmpPre, SOp.dst, bP, bF, bR, Lvm6.X.bN2, bQ, bBase, bOcc])]
  have hP6 := (m1 _ (trkB (by decide) (by decide))).trans e1
  have hF6 := (m1 _ (trkB (by decide) (by decide))).trans e2
  have hR6 := (m1 _ (trkB (by decide) (by decide))).trans e3
  have hN6 := (m1 _ (trkB (by decide) (by decide))).trans e4
  generalize semXIR I (sIR (cmpPre ℓ B)) s5 = s6 at m1 m2 m3 z6 r6 hP6 hF6 hR6 hN6
  
  obtain ⟨g1, -, g3, g4, g5', g6, g7⟩ := cmpLoop_sem I s6 m3 (ℓ := ℓ) (B := B) (P0 := tbBase M₀ tS r + q)
    (occ := tbOcc M₀ tS r) (by simp only [regs]; omega) hE (by omega) hP6 ((r6 _ (by simp)).trans oc5) hR6 hF6
    hN6 (fun j hj ↦ by
      obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
      simp only [regs] at o1 ⊢
      exact ⟨o1, o3, by omega⟩)
  generalize semXIR I (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) s6 = s7 at g1 g3 g4 g5' g6 g7
  
  have hQ7 : rd s7.M bQ = toWord q := by rw [g5', r6 _ (by simp), q5]
  obtain ⟨n1, n2, n3, -⟩ := sIR_sem I (rd s7.M) [.op .add bQ bQ cOne] s7 (rd s7.M) g1 ok_incQ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  
  have h6 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s6.M x = rd s.M x := fun x hx hx' ↦ by
    rw [m2 x hx, f2 x hx (by omega), h4 x hx (by omega)]
  have h7 : ∀ x, regs ≤ x → (x < flA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) →
      rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M x = rd s.M x := fun x hx hx' ↦ by
    rw [n2 x hx, g4 x hx (by omega), h6 x hx (by omega)]
  refine ⟨n3, ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [n1 _ (trkB (by decide) (by decide))]
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, bQ, cOne]
    rw [show (194 : ℕ) = bQ from rfl, hQ7, show rd s7.M 0 = 1 from g1.2 0 (by decide)]
    exact add_one_toWord q
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bBase]),
      g6, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bOcc]),
      g7, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [h7 x hx (by omega), hS x hx hx']
  · have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h7 _ (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega), this]
  · obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
    have e7 : rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M (flA B ℓ + j) = rd s7.M (flA B ℓ + j) :=
      n2 _ (by simp only [regs]; omega)
    rw [e7, g3 j hj, h6 _ (by simp only [regs]; omega) (by omega), h6 _ o1 (by omega), m2 _ (by
      simp only [regs]; omega)]
    refine (flag_step (hF j hj) (f1 j hj) ?_).trans forall_lt_succ'
    simp only [rdK]
    rw [hS _ o1 o2]

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescSbL

section ScopeSubfield32GlueXBTr0








set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

open Lvm6.X

theorem tr0IRB_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {base : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (s : St) (hM : Inv s.M)
    (hb : regs ≤ base) (hb2 : base + 32 * 2 ^ h < 2 ^ 64)
    (hdis0 : base + 32 * 2 ^ h ≤ bf 0 ∨ bf 0 + 128 * 2 ^ h ≤ base)
    (row : ℕ → List BF64) (hrow : ∀ p < 2 ^ h, ∀ t < 32, rdK s.M (base + 32 * p + t) = (row p).getD t 0)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {c : ℕ × ℕ × LeanVM.Protocol.Compile.Word}
    (hc : cs[0]? = some c) (hc1 : c.1 = h) (hcr : ∀ p < 2 ^ h, c.2.2 p = row p)
    (hB : ∀ k ≤ 6, regs ≤ bf k ∧ bf k + bsz h 0 6 k < 2 ^ 64 ∧ bf k + bsz h 0 6 k ≤ s.M.size)
    (hC : ∀ k < 6, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → bf k + bsz h 0 6 k ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ bf k)
    (hDC : ∀ k < 6, ∀ k' ≤ 6, ch k + 4 ≤ bf k' ∨ bf k' + bsz h 0 6 k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * 6 ≤ tS ∨ tS + 2 * 6 ≤ tb) (h64 : tb + 2 * 6 < 2 ^ 64)
    (h64' : tS + 2 * 6 < 2 ^ 64) (hs1 : tb + 2 * 6 ≤ s.M.size) (hs2 : tS + 2 * 6 ≤ s.M.size)
    (hDT : ∀ k ≤ 6, (tb + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tb) ∧ (tS + 2 * 6 ≤ bf k ∨ bf k + bsz h 0 6 k ≤ tS))
    (hch : ∀ k < 6, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.tr0IRB h base bf ch tb tS) s
    Lvm6.Subfield32.X.ChainW s'.M h hh 0 6 bf l (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs) ∧ TabW s'.M 6 0 tb tS bf 6 ∧ Inv s'.M ∧
      s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k ≤ 6, x < bf k ∨ bf k + bsz h 0 6 k ≤ x) →
        (x < tb ∨ tb + 2 * 6 ≤ x) → (x < tS ∨ tS + 2 * 6 ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  have e0 : bsz h 0 6 0 = 128 * 2 ^ h := by
    rw [bsz, show h + (0 + 6 - 0) = h + 6 by omega, pow_add]; ring
  obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
  rw [e0] at b0' b0s
  obtain ⟨x1, x2, x3, x4⟩ := expIRB_sem I s hM hb hb2 b0 b0' b0s hdis0
  have hW := Lvm6.Subfield32.XB.expIR_holds_wordEB I s hM hb hb2 b0 b0' b0s hdis0 row hrow hc hc1 hcr
  have z1 := size_sem I (expIRB h base (bf 0)) s
  simp only [s', Lvm6.Subfield32.Desc.tr0IRB, semXIR_seq]
  generalize semXIR I (expIRB h base (bf 0)) s = s1 at x1 x2 x3 x4 hW z1
  have hch1 : ∀ k < 6, rdE2 s1.M (ch k) = (l.getD k (0, 0)).1 ∧
      rdE2 s1.M (ch k + 2) = (l.getD k (0, 0)).2 := by
    intro k hk
    obtain ⟨c0, -⟩ := hC k hk
    have hd0 := hDC k hk 0 (by omega)
    rw [e0] at hd0
    simp only [regs] at c0
    have fr : ∀ i < 4, rd s1.M (ch k + i) = rd s.M (ch k + i) := fun i hi ↦
      x4 _ (by simp only [regs]; omega) (by omega)
    obtain ⟨e1, e2⟩ := hch k hk
    refine ⟨(rdE2_of_frame (by simpa using fr 0 (by omega)) (fr 1 (by omega))).trans e1, ?_⟩
    exact (rdE2_of_frame (fr 2 (by omega)) (by rw [Nat.add_assoc]; exact fr 3 (by omega))).trans e2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Lvm6.Subfield32.X.trIR_sem I hh (m := 0) (j := 6) (bf := bf) (ch := ch) l
    (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) h cs) s1 x1 (by omega)
    (fun k hk ↦ by obtain ⟨y1, y2, y3⟩ := hB k hk; exact ⟨y1, y2, by rw [z1]; exact y3⟩) hC hD
    (fun k hk k' _ hk' ↦ hDC k hk k' hk') htb htS hd h64 h64' (by rw [z1]; exact hs1) (by rw [z1]; exact hs2)
    hDT hW hch1
  refine ⟨a1, a2, a3, a4.trans x2, a5.trans z1, fun x hx hk h1 h2 ↦ ?_⟩
  rw [a6 x hx (fun k hk1 hk2 ↦ hk k hk2) h1 h2]
  have := hk 0 (by omega)
  rw [e0] at this
  exact x4 x hx this

end Lvm6.Subfield32.XB

end ScopeSubfield32GlueXBTr0

section ScopeSubfield32GlueXDescGroups






set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

structure GroupSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (sz : ℕ) (g : GroupX) (r : ℕ) : Prop where
  h64 : colB + str * g.n < 2 ^ 64
  hsz : colB + str * g.n ≤ sz
  hr64 : r + g.nr < 2 ^ 64
  hmS : ∀ j < g.nr, (Ss (r + j)).length = g.m
  hm : g.m ≤ 2 ^ ℓ
  hSn : ∀ j < g.nr, ∀ x ∈ Ss (r + j), x < 2 ^ ℓ
  hsw : WF g.sb
  hsl : AllBelow rRd g.sb
  hw : WF g.ld
  hl : AllBelow rRd g.ld
  hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss (r + j)) (fun s ↦ Q (r + j) s ∧ rd s.M rRd = toWord (r + j))
  hld : ∀ j < g.nr, ∀ q < g.n,
    LoadOkB I (.seq (.blk [.const rRd (toWord (r + j)), .const Lvm6.X.rLn (toWord q)]) g.ld) ℓ B M₀ (ys (r + j) q)
  hstep : ∀ j < g.nr, ∀ s s', Q (r + j) s → Lvm6.Subfield32.X.RoundPost N ℓ B colB str g.n (Ss (r + j)) (ys (r + j)) s s' →
    Q (r + (j + 1)) s'

def GroupsSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (sz : ℕ) : List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => Lvm6.Subfield32.X.GroupSem I N ℓ B colB str M₀ Ss ys Q sz g r ∧ Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ Ss ys Q sz gs (r + g.nr)

theorem groupsX_sem (I : Array Word) {N ℓ B colB str : ℕ} (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (hQ : ∀ j, HeapPred (Q j)) :
    ∀ (gs : List GroupX) (r : ℕ) (s : St), Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ Ss ys Q s.M.size gs r → Inv s.M →
      Q r s → rd s.M rRd = toWord r → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      Q (r + (gs.map GroupX.nr).sum) (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s) ∧
        Inv (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M ∧ (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).o = s.o ∧
        (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M.size = s.M.size ∧
        rd (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M rRd = toWord (r + (gs.map GroupX.nr).sum) ∧
        ∀ x, regs ≤ x → x < B → rd (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M x = rd M₀ x
  | [], r, s, _, hM, hQ0, hR, h0 => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hQ0, hM, rfl, rfl, hR, h0⟩
  | g :: gs, r, s, ⟨hg, hgs⟩, hM, hQ0, hR, h0 => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Lvm6.Subfield32.X.groupX_sem I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str)
      (r0 := r) g M₀ (fun j ↦ Ss (r + j)) (fun j ↦ ys (r + j)) (fun j ↦ Q (r + j)) hN hN64 hB hcol hstr hg.h64
      hg.hr64 hg.hmS hg.hm hg.hSn hg.hsw hg.hsl hg.hw hg.hl (fun j ↦ hQ (r + j)) hg.hsb hg.hld hg.hstep s hM
      (by simpa only [Nat.add_zero] using hQ0) hR h0 hg.hsz
    rw [Lvm6.Subfield32.Desc.groupsX, semXIR_seq]
    generalize semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s = s1 at a1 a2 a3 a4 a5 a6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Lvm6.Subfield32.X.groupsX_sem I M₀ Ss ys Q hN hN64 hB hcol hstr hQ gs (r + g.nr) s1
      (by rw [a4]; exact hgs) a2 a1 a5 a6
    have e : r + g.nr + (gs.map GroupX.nr).sum = r + ((g :: gs).map GroupX.nr).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [e] at b1 b5
    exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5, b6⟩

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescGroups

section ScopeSubfield32GlueXDescSb







set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

theorem TabOk.of_heap {N B ℓ : ℕ} {M M' : Mem} (h : Lvm6.Subfield32.X.TabOk N B ℓ M) (hB : regs ≤ B)
    (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : Lvm6.Subfield32.X.TabOk N B ℓ M' := fun v hv i hi ↦ by
  have := h v hv i hi
  simp only [rdK] at this ⊢
  rw [hh _ (le_trans hB (by simp only [tbA', yA]; omega)), this]

theorem FlagInv.of_heap {M₀ M M' : Mem} {N ℓ B colB str d tS r q : ℕ} (h : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M)
    (hB : regs ≤ B) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q M' :=
  fun j hj ↦ by rw [hh _ (le_trans hB (by simp only [flA, yA]; omega))]; exact h j hj

open Classical in

theorem sbSpec_eq (M₀ : Mem) (N ℓ colB str d tS r : ℕ) :
    Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r =
      ((List.range (2 ^ ℓ)).filter fun j ↦ decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j)).take (d + 3) := by
  unfold Lvm6.Subfield32.X.sbSpec
  exact congrArg (List.take (d + 3)) (List.filter_congr fun j _ ↦ decide_eq_decide.2 Iff.rfl)

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescSb

section ScopeSubfield32GlueXDescSbW








set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

def sbHead (N ℓ B tS : ℕ) : XIR := .seq (sIR (sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) (zeroIR (2 ^ ℓ) (flA B ℓ)))

theorem semXIR_sbIR (I : Array Word) (N ℓ B colB str d tS K : ℕ) (s : St) :
    semXIR I (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) s = semXIR I (scanIR ℓ B d)
      (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d)) (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)) := by
  simp only [Lvm6.Subfield32.Desc.sbIR, Lvm6.Subfield32.X.sbHead, semXIR_seq]

theorem hasOut_sbIR (N ℓ B colB str d tS K : ℕ) : hasOut (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) = false := by
  simp [Lvm6.Subfield32.Desc.sbIR, Lvm6.Subfield32.Desc.laneB2, scanIR, scanBody, cmpBody, sbPro, hasOut, hasOut_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    Lvm6.Subfield32.Frame.hasOut_wtabNIR', Lvm6.Subfield32.Frame.hasOut_fwd2NIR']

theorem sbHead_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B tS r : ℕ} (M₀ : Mem) (hN : N ≤ 64)
    (hN1 : 1 ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hR : rd s.M xR = toWord r) (hS : SrcEq M₀ B ℓ s.M)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64) :
    let t := semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s
    Inv t.M ∧ t.M.size = s.M.size ∧ rd t.M bQ = toWord 0 ∧ rd t.M bBase = toWord (tbBase M₀ tS r) ∧
      rd t.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ t.M ∧ Lvm6.Subfield32.X.TabOk N B ℓ t.M ∧
      ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0 := by
  intro t
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have hT1' := hT1
  simp only [OutB, regs] at hT1'
  obtain ⟨p0, p1, p2, p3⟩ := sbPro_run (tS := tS) (rd s.M) (rd s.M) hR (hM.2 0 (by decide)) (by omega)
    (by simp only [regs]; omega)
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (sbPro tS) s (rd s.M) hM (ok_sbPro tS) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have eB : rd s.M (r + r + tS) = toWord (tbBase M₀ tS r) := by
    rw [show r + r + tS = tS + 2 * r by ring, hS _ hT1.1 hT1.2, tbBase, Lvm6.X.toWord_toNat]
  have eO : rd s.M (r + r + tS + 1) = toWord (tbOcc M₀ tS r) := by
    rw [show r + r + tS + 1 = tS + 2 * r + 1 by ring, hS _ hT2.1 hT2.2, tbOcc, Lvm6.X.toWord_toNat]
  have hBa1 := (a1 bBase (trkB (by decide) (by decide))).trans (p1.trans eB)
  have hO1 := (a1 bOcc (trkB (by decide) (by decide))).trans (p2.trans eO)
  have hQ1 := (a1 bQ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (sbPro tS) s
  simp only [t, Lvm6.Subfield32.X.sbHead, semXIR_seq]
  generalize semXIR I (sIR (sbPro tS)) s = s1 at a1 a2 a3 hBa1 hO1 hQ1 z1
  obtain ⟨w1, w2, w3, w4⟩ := Lvm6.Subfield32.NTT.wtabNIR_sem I s1 a3 hN hN1 (tb := tbA' B ℓ) (by simp only [regs]; omega)
    (by omega) (by omega)
  have k2 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) s1).M x = rd s1.M x := fun x h1 h2 ↦
    keepHi I (Lvm6.Subfield32.Frame.wf_wtabNIR ..) (Lvm6.Subfield32.Frame.allBelow_wtabNIR ..) s1 a3 h1 h2
  generalize semXIR I (Lvm6.Subfield32.NTT.wtabNIR N (tbA' B ℓ)) s1 = s2 at w1 w2 w3 w4 k2
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 w3 (n := 2 ^ ℓ) (dst := flA B ℓ) hL (by simp only [regs]; omega)
    (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2).M x = rd s2.M x :=
    fun x h1 h2 ↦ keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 w3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2
  generalize semXIR I (zeroIR (2 ^ ℓ) (flA B ℓ)) s2 = s3 at c1 c2 c3 k3 z3
  have g3 : ∀ x, 190 ≤ x → x < 256 → rd s3.M x = rd s1.M x := fun x h1 h2 ↦ by
    rw [k3 x (by omega) h2, k2 x (by omega) h2]
  refine ⟨c3, by rw [z3, w4, z1], ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ c1 j hj⟩
  · rw [g3 _ (by decide) (by decide), hQ1]
  · rw [g3 _ (by decide) (by decide), hBa1]
  · rw [g3 _ (by decide) (by decide), hO1]
  · simp only [regs] at hx
    rw [c2 x (by simp only [regs]; omega) (by omega), w2 x (by simp only [regs]; omega) (by omega),
      a2 x (by simp only [regs]; omega), hS x (by simp only [regs]; omega) hx']
  · have := w1 v hv i hi
    simp only [rdK] at this ⊢
    rw [c2 _ (by simp only [regs]; omega) (by omega), this]

theorem sbLanes_sem (I : Array Word) (t : St) (hM : Inv t.M) {N ℓ B colB str d tS r K : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ t.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ) (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd t.M bQ = toWord 0) (hBa : rd t.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd t.M bOcc = toWord (tbOcc M₀ tS r)) (hS : SrcEq M₀ B ℓ t.M) (hT : Lvm6.Subfield32.X.TabOk N B ℓ t.M)
    (hF : ∀ j < 2 ^ ℓ, rd t.M (flA B ℓ + j) = 0) :
    let t' := semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d)) t
    Inv t'.M ∧ t'.M.size = t.M.size ∧ SrcEq M₀ B ℓ t'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (tbOcc M₀ tS r) t'.M := by
  intro t'
  have hs := hM.1
  simp only [regs] at hB hs
  let Q : ℕ → St → Prop := fun q u ↦ Inv u.M ∧ u.M.size = t.M.size ∧ rd u.M bQ = toWord q ∧
    rd u.M bBase = toWord (tbBase M₀ tS r) ∧ rd u.M bOcc = toWord (tbOcc M₀ tS r) ∧ SrcEq M₀ B ℓ u.M ∧
    Lvm6.Subfield32.X.TabOk N B ℓ u.M ∧ Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q u.M
  have hE0 : ∀ i, i ≠ Lvm6.X.bC1 → i ≠ cTmp → rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) i = rd t.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hH0 : ∀ x, regs ≤ x → rd (entryK Lvm6.X.bC1 bOcc (toWord K) t.M) x = rd t.M x := fun x hx ↦
    hE0 x (by simp only [regs, Lvm6.X.bC1] at hx ⊢; omega) (by simp only [regs, cTmp] at hx ⊢; omega)
  have h0 : Q 0 ⟨entryK Lvm6.X.bC1 bOcc (toWord K) t.M, t.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, hS.of_heap hH0,
      hT.of_heap (by simp only [regs]; omega) hH0, fun j hj ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hQ]
    · rw [hE0 _ (by decide) (by decide), hBa]
    · rw [hE0 _ (by decide) (by decide), hO]
    · refine ⟨fun _ q' hq' ↦ absurd hq' (Nat.not_lt_zero _), fun _ ↦ ?_⟩
      rw [hH0 _ (by simp only [regs, flA, yA]; omega), hF j hj]
  have hstep : ∀ q u, q < tbOcc M₀ tS r → Q q u →
      Q (q + 1) (decS Lvm6.X.bC1 (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u)) := by
    rintro q u hq ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := Lvm6.Subfield32.X.laneB_sem I u i1 M₀ hN hℓN (by simp only [regs]; omega) hE
      (by omega) hNN hd (hW q hq) (hC q hq).1 (hC q hq).2 i3 i4 i5 i6 i7 i8
    have hh : ∀ x, regs ≤ x → rd (decS Lvm6.X.bC1 (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u)).M x =
        rd (semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) u).M x := fun x hx ↦
      rd_decS (by simp only [regs, Lvm6.X.bC1] at hx ⊢; omega) _
    refine ⟨inv_decS l1 (by decide), by rw [size_decS, size_sem, i2], ?_, ?_, ?_, l5.of_heap hh,
      l6.of_heap (by simp only [regs]; omega) hh, l7.of_heap (by simp only [regs]; omega) hh⟩
    · rw [rd_decS (by decide), l2]
    · rw [rd_decS (by decide), l3, i4]
    · rw [rd_decS (by decide), l4, i5]
  obtain ⟨g1, g2, -, -, -, g6, -, g8⟩ := loopK_runLe I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) Q t hM (c := Lvm6.X.bC1) (n := bOcc)
    (m := tbOcc M₀ tS r) (K := K) (by decide) (by decide) (by decide) (by decide) hO hoK hK h0 hstep
  exact ⟨g1, g2, g6, g8⟩

open Classical in

theorem sbIR_okW (I : Array Word) {N ℓ B colB str d tS K r : ℕ} (M₀ : Mem) (hN : N ≤ 64) (hN1 : 1 ≤ N)
    (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ)
    (hK : K < 2 ^ 64) (hoK : tbOcc M₀ tS r ≤ K)
    (hT1 : OutB B ℓ (tS + 2 * r)) (hT2 : OutB B ℓ (tS + 2 * r + 1)) (hT3 : tS + 2 * r + 1 < 2 ^ 64)
    (hW : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ q < tbOcc M₀ tS r, (∀ x < d + 1, OutB B ℓ (colB + str * q + x)) ∧ colB + str * q + (d + 1) < 2 ^ 64) :
    SbOkW I (Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) B ℓ (Lvm6.Subfield32.X.sbSpec M₀ N ℓ colB str d tS r) (PreB M₀ B ℓ r) := by
  rintro s ⟨hR, hS⟩ hM hsz
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := Lvm6.Subfield32.X.sbHead_sem I s hM M₀ hN hN1 hB hE hsz hNN hR hS hT1 hT2 hT3
    (N := N) (ℓ := ℓ) (tS := tS)
  have hsz1 : fdEnd B ℓ ≤ (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s).M.size := by rw [a2]; exact hsz
  obtain ⟨g1, g2, g6, g8⟩ := Lvm6.Subfield32.X.sbLanes_sem I _ a1 M₀ hN hℓN hB hE hsz1 hNN (by omega) hK hoK hW hC a3 a4 a5 a6 a7
    a8 (colB := colB) (str := str) (d := d)
  have hsz2 : fdEnd B ℓ ≤ (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d))
      (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)).M.size := by rw [g2]; exact hsz1
  have hG : ∀ j < 2 ^ ℓ, rd (semXIR I (.loopK Lvm6.X.bC1 bOcc (toWord K) (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d))
      (semXIR I (Lvm6.Subfield32.X.sbHead N ℓ B tS) s)).M (flA B ℓ + j) = 0 ↔
      (fun j ↦ @decide (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)) j = true := fun j hj ↦
    (g8 j hj).trans (@decide_eq_true_iff (Lvm6.Subfield32.X.GoodB M₀ N ℓ colB str d tS r j) (Classical.propDecidable _)).symm
  obtain ⟨d1, d2, d3⟩ := scanIR_sem I _ g1 _ hB hE hsz2 hd hG
  rw [Lvm6.Subfield32.X.sbSpec_eq, Lvm6.Subfield32.X.semXIR_sbIR]
  refine ⟨d2, d1, ?_, fun x hx hx' ↦ ?_⟩
  · rw [← Lvm6.Subfield32.X.semXIR_sbIR]; exact sem_o I _ s (Lvm6.Subfield32.X.hasOut_sbIR ..)
  · have hdE : sA B + (d + 3) ≤ fdEnd B ℓ := by simp only [sA, fdEnd]; omega
    rw [d3 x hx (by omega), g6 x hx hx', hS x hx hx']

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescSbW

section ScopeSubfield32GlueXDescLv










set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

open Classical in

noncomputable def sbList (M₀ : Mem) (N ℓ d tS r : ℕ) (C : ℕ → ℕ → BF64) : List ℕ :=
  ((List.range (2 ^ ℓ)).filter fun j ↦ decide (∀ q < tbOcc M₀ tS r,
    fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then C q x else 0) j =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))).take (d + 3)

noncomputable def colsL (M₀ : Mem) (N ℓ d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) : ℕ → ℕ → ℕ → BF64
  | 0 => C₀
  | r + 1 => fun q x ↦ Lvm6.Subfield32.FD.fd1 N ℓ (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r)) (ysF M₀ tb r q) x

def QL (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (r : ℕ) (s : St) : Prop :=
  ColsAt s.M colB str d (nc r) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r) ∧ ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x

theorem heapPred_QL (M₀ : Mem) {N ℓ B colB str d tb tS : ℕ} (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    (hc : regs ≤ colB) (r : ℕ) : HeapPred (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc r) := by
  intro s s' _ _ he ⟨h1, h2⟩
  refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (he x hx).trans (h2 x hx hxB)⟩
  rw [← h1 q hq x hx]
  simp only [rdK]
  rw [he _ (le_trans hc (by omega))]

theorem sbSpec_eq_sbList {M M₀ : Mem} {N ℓ colB str d tS r : ℕ} {C : ℕ → ℕ → BF64}
    (hb : tbBase M tS r = tbBase M₀ tS r) (ho : tbOcc M tS r = tbOcc M₀ tS r)
    (hw : ∀ q < tbOcc M₀ tS r, ∀ j < 2 ^ ℓ, rdK M (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) =
      rdK M₀ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j))
    (hc : ColsAt M colB str d (tbOcc M₀ tS r) C) :
    Lvm6.Subfield32.X.sbSpec M N ℓ colB str d tS r = Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r C := by
  rw [Lvm6.Subfield32.X.sbSpec_eq, Lvm6.Subfield32.X.sbList]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj' : j < 2 ^ ℓ := List.mem_range.1 hj
  simp only [Lvm6.Subfield32.X.GoodB, Lvm6.Subfield32.X.encRow, hb, ho]
  refine forall₂_congr fun q hq ↦ ?_
  rw [hw q hq j hj']
  have e : (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0) =
      (fun x ↦ if x < d + 1 then C q x else 0) := by
    funext x
    split_ifs with h
    · exact hc q hq x h
    · rfl
  rw [e]

def GrpOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) (g : GroupX)
    (r : ℕ) : Prop :=
  ∃ K, g.sb = Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K ∧ g.ld = ldF tb B ℓ ∧ g.m = d + 3 ∧ K < 2 ^ 64 ∧
    colB + str * g.n < 2 ^ 64 ∧ colB + str * g.n ≤ sz ∧ r + g.nr < 2 ^ 64 ∧
    ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ tbOcc M₀ tS (r + j) ≤ K ∧
      tbOcc M₀ tS (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧
      tbOcc M₀ tb (r + j) ≤ 4096 ∧
      (∀ q < tbOcc M₀ tS (r + j), ∀ p < 2 ^ ℓ, regs ≤ tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p ∧
        tbBase M₀ tS (r + j) + q + tbOcc M₀ tS (r + j) * p < B) ∧
      (∀ q < g.n, regs ≤ tbBase M₀ tb (r + j) + q ∧
        ∀ p < 2 ^ ℓ, tbBase M₀ tb (r + j) + q + tbOcc M₀ tb (r + j) * p < B) ∧
      (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS (r + j) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3

theorem groupSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (g : GroupX) (r : ℕ) (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (hg : Lvm6.Subfield32.X.GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r) :
    Lvm6.Subfield32.X.GroupSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
      (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz g r := by
  obtain ⟨K, hsb, hld, hgm, hK, h64, hsz, hr64, hR⟩ := hg
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  refine ⟨h64, hsz, hr64, fun j hj ↦ by rw [hgm]; exact (hR j hj).2.2.2.2.2.2.2.2.2, by omega,
    fun j _ x hx ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hx)).1,
    by rw [hsb]; exact Lvm6.Subfield32.X.wf_sbIR .., by rw [hsb]; exact Lvm6.Subfield32.X.allBelow_sbIR .., by rw [hld]; exact wf_ldF ..,
    by rw [hld]; exact allBelow_ldF .., ?_, ?_, ?_⟩
  · 
    rintro j hj s ⟨⟨hC, h0⟩, hRd⟩ hM hsz'
    obtain ⟨t1, -, hK', hnc, hncn, -, -, hWd, -, -⟩ := hR j hj
    rw [hsb]
    have hb : tbBase s.M tS (r + j) = tbBase M₀ tS (r + j) := by
      simp only [tbBase]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have ho : tbOcc s.M tS (r + j) = tbOcc M₀ tS (r + j) := by
      simp only [tbOcc]; rw [h0 _ (le_trans htS (by omega)) (by omega)]
    have hok := Lvm6.Subfield32.X.sbIR_okW I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str) (d := d) (tS := tS) (K := K)
      (r := r + j) s.M hN hN1 hℓN hB hE hNN hd hK (by rw [ho]; exact hK')
      ⟨le_trans htS (by omega), Or.inl (by omega)⟩ ⟨le_trans htS (by omega), Or.inl (by omega)⟩ (by omega)
      (fun q hq p hp ↦ by
        rw [ho] at hq
        rw [hb, ho]
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        exact ⟨⟨a1, Or.inl (by omega)⟩, by omega⟩)
      (fun q hq ↦ by
        rw [ho] at hq
        have hm : str * (q + 1) ≤ str * g.n := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at hm
        exact ⟨fun x hx ↦ ⟨le_trans hB (by omega), Or.inr (by omega)⟩, by omega⟩)
    have e := Lvm6.Subfield32.X.sbSpec_eq_sbList (N := N) (colB := colB) (str := str) (d := d)
      (C := Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j)) hb ho
      (fun q hq p hp ↦ by
        obtain ⟨a1, a2⟩ := hWd q hq p hp
        simp only [rdK]; rw [h0 _ a1 a2])
      (fun q hq x hx ↦ hC q (by omega) x hx)
    rw [e] at hok
    exact hok s ⟨hRd, fun _ _ _ ↦ rfl⟩ hM hsz'
  · 
    intro j hj q hq
    obtain ⟨-, t2, -, -, -, -, hocc, -, hL, -⟩ := hR j hj
    obtain ⟨a1, a2⟩ := hL q hq
    rw [hld]
    exact ldF_ok I M₀ htb t2 hocc a1 a2 hE
  · 
    rintro j hj s s' ⟨_, h0⟩ ⟨-, -, -, hcols, hfr⟩
    obtain ⟨-, -, -, -, -, hn1, -⟩ := hR j hj
    refine ⟨fun q hq x hx ↦ ?_, fun x hx hxB ↦ (hfr x hx (Or.inl hxB)).trans (h0 x hx hxB)⟩
    rw [hcols q (by omega) x (by omega)]
    rfl

def GrpsOK (M₀ : Mem) (N ℓ B colB str d tb tS : ℕ) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ) (sz : ℕ) :
    List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => Lvm6.Subfield32.X.GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r ∧ Lvm6.Subfield32.X.GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs (r + g.nr)

theorem groupsSem_L (I : Array Word) {N ℓ B colB str d tb tS : ℕ} (M₀ : Mem) (C₀ : ℕ → ℕ → BF64) (nc : ℕ → ℕ)
    {sz : ℕ} (hN : N ≤ 64) (hN1 : 1 ≤ N) (hℓN : ℓ ≤ N) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 3 ≤ 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB)
    (hstr : 2 ^ ℓ ≤ str) (htb : regs ≤ tb) (htS : regs ≤ tS) :
    ∀ (gs : List GroupX) (r : ℕ), Lvm6.Subfield32.X.GrpsOK M₀ N ℓ B colB str d tb tS C₀ nc sz gs r →
      Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ (fun r ↦ Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r))
        (fun r ↦ ysF M₀ tb r) (Lvm6.Subfield32.X.QL M₀ N ℓ B colB str d tb tS C₀ nc) sz gs r
  | [], _, _ => trivial
  | g :: gs, r, ⟨h1, h2⟩ =>
    ⟨Lvm6.Subfield32.X.groupSem_L I M₀ C₀ nc g r hN hN1 hℓN hB hE hNN hd hcol hstr htb htS h1,
      Lvm6.Subfield32.X.groupsSem_L I M₀ C₀ nc hN hN1 hℓN hB hE hNN hd hcol hstr htb htS gs (r + g.nr) h2⟩

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXDescLv
end BroadPackedBundle0293

section BroadSubfield32Budget
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
namespace Lvm6.Subfield32
open RecursionFast Lvm.X Lvm6.CompactB Lvm6.Subfield32.Static Lvm6.Subfield32.Desc

private def OkX (p : XIR) (C S : ℕ) : Prop :=
  wellFormed p = true ∧ fixed p = true ∧ Lvm6.FD.hasOutF p = false ∧ cost p 0 ≤ C ∧ sizeIR p ≤ S

private def okXB (p : XIR) (C S : ℕ) : Bool :=
  wellFormed p && fixed p && !Lvm6.FD.hasOutF p && decide (cost p 0 ≤ C) && decide (sizeIR p ≤ S)

private theorem okX_of_okXB {p : XIR} {C S : ℕ} (h : okXB p C S = true) : OkX p C S := by
  unfold okXB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem OkX.seq {p q : XIR} {Cp Sp Cq Sq : ℕ}
    (hp : OkX p Cp Sp) (hq : OkX q Cq Sq) : OkX (.seq p q) (Cp + Cq + 1) (Sp + Sq + 1) :=
  ⟨by simp [wellFormed, hp.1, hq.1], by simp [fixed, hp.2.1, hq.2.1],
   by simp [Lvm6.FD.hasOutF, hp.2.2.1, hq.2.2.1],
   by simp only [cost]; have := hp.2.2.2.1; have := hq.2.2.2.1; omega,
   by simp only [sizeIR]; have := hp.2.2.2.2; have := hq.2.2.2.2; omega⟩

private theorem OkX.mono {p : XIR} {C S C' S' : ℕ}
    (hp : OkX p C S) (hC : C ≤ C') (hS : S ≤ S') : OkX p C' S' :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans hC, hp.2.2.2.2.trans hS⟩

private theorem OkX.loopK {c n : ℕ} {K : Word} {b : XIR} {Cb Sb : ℕ}
    (hc : decide (4 < c ∧ n ≠ c ∧ n ≠ cTmp) && decide (c < regs) = true)
    (hw : writesB b c = false) (hb : OkX b Cb Sb) :
    OkX (.loopK c n K b) (8 + K.toNat * (Cb + 3)) (Sb + 11) :=
  ⟨by simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp [wellFormed, hc, hw, hb.1],
   hb.2.1, hb.2.2.1,
   by simp only [cost]; have := Nat.mul_le_mul_left K.toNat (Nat.add_le_add_right hb.2.2.2.1 3); omega,
   by simp only [sizeIR]; have := hb.2.2.2.2; omega⟩

private theorem hasOutF_eq_hasOut : ∀ p : XIR, Lvm6.FD.hasOutF p = hasOut p
  | .blk _ => rfl
  | .load .. => rfl
  | .store .. => rfl
  | .input .. => rfl
  | .out _ => rfl
  | .seq p q => by simp [Lvm6.FD.hasOutF, hasOut, hasOutF_eq_hasOut p, hasOutF_eq_hasOut q]
  | .ite _ p q => by simp [Lvm6.FD.hasOutF, hasOut, hasOutF_eq_hasOut p, hasOutF_eq_hasOut q]
  | .loopK _ _ _ b => hasOutF_eq_hasOut b
  | .loopT _ _ _ b => hasOutF_eq_hasOut b

private theorem sizeIR_cpsIR_tight : ∀ tab, sizeIR (Lvm6.X.cpsIR tab) ≤ 12 * tab.length + 1
  | [] => by decide
  | e :: es => by
    have h1 := sizeIR_cpsIR_tight es
    have h2 : sizeIR (Lvm6.X.cp1IR (false, 0, 0)) = 11 := by decide
    simp only [Lvm6.X.cpsIR, sizeIR, Lvm6.X.sizeIR_cp1IR, h2, List.length_cons]
    omega

private theorem ok_fillIRBC : OkX fillIRBC 7200 4081 := by
  refine ⟨(wellFormed_iff _).mpr (Lvm6.X.wf_cpsIR fillTabBC),
    (fixed_iff _).mpr (Lvm6.X.noLoopT_cpsIR fillTabBC),
    by rw [hasOutF_eq_hasOut]; exact Lvm6.X.hasOut_cpsIR fillTabBC,
    (Lvm6.X.cost_cpsIR 0 fillTabBC).trans (by rw [fillTabBC_facts.2.2]; decide),
    (sizeIR_cpsIR_tight fillTabBC).trans (by rw [fillTabBC_facts.2.2])⟩

private theorem ok_finXB : OkX Lvm6.XB.finXB 1704005 125 :=
  okX_of_okXB (by decide +kernel)

/-- Compositional check for a `sbIR` block given pre-checked `head`, `laneB2`, and `scanIR`. -/
private theorem ok_sbIR {N ℓ B colB str d tS K : ℕ}
    {Ch Sh Cl Sl Cs Ss : ℕ}
    (hh : OkX (.seq (Lvm6.X.sIR (Lvm6.X.sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ)) (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ)))) Ch Sh)
    (hl : OkX (laneB2 N ℓ B colB str d) Cl Sl)
    (hwl : writesB (laneB2 N ℓ B colB str d) Lvm6.X.bC1 = false)
    (hs : OkX (Lvm6.X.scanIR ℓ B d) Cs Ss)
    (hK : K < 2 ^ 64) :
    OkX (sbIR N ℓ B colB str d tS K)
      (Ch + (8 + K * (Cl + 3) + Cs + 1) + 1) (Sh + (Sl + 11 + Ss + 1) + 1) := by
  have h1 : OkX (.loopK Lvm6.X.bC1 Lvm6.X.bOcc (toWord K) (laneB2 N ℓ B colB str d))
      (8 + K * (Cl + 3)) (Sl + 11) := by
    have := OkX.loopK (c := Lvm6.X.bC1) (n := Lvm6.X.bOcc) (K := toWord K)
      (by decide) hwl hl
    rwa [toNat_toWord hK] at this
  have h2 := h1.seq hs
  unfold sbIR
  have hseq : ∀ (a b c d : XIR),
      wellFormed (.seq a (.seq b (.seq c d))) = (wellFormed (.seq a (.seq b c)) && wellFormed d) ∧
      fixed (.seq a (.seq b (.seq c d))) = (fixed (.seq a (.seq b c)) && fixed d) ∧
      Lvm6.FD.hasOutF (.seq a (.seq b (.seq c d))) = (Lvm6.FD.hasOutF (.seq a (.seq b c)) || Lvm6.FD.hasOutF d) ∧
      cost (.seq a (.seq b (.seq c d))) 0 = cost (.seq a (.seq b c)) 0 + cost d 0 + 1 ∧
      sizeIR (.seq a (.seq b (.seq c d))) = sizeIR (.seq a (.seq b c)) + sizeIR d + 1 := fun a b c d => by
    simp only [wellFormed, fixed, Lvm6.FD.hasOutF, cost, sizeIR, Bool.and_assoc, Bool.or_assoc]
    exact ⟨trivial, trivial, trivial, by omega, by omega⟩
  obtain ⟨hw, hf, ho, hc, hsz⟩ := hseq (Lvm6.X.sIR (Lvm6.X.sbPro tS))
    (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ)) (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ))
    (.seq (.loopK Lvm6.X.bC1 Lvm6.X.bOcc (toWord K) (laneB2 N ℓ B colB str d)) (Lvm6.X.scanIR ℓ B d))
  refine ⟨by rw [hw, hh.1, h2.1]; rfl, by rw [hf, hh.2.1, h2.2.1]; rfl,
    by rw [ho, hh.2.2.1, h2.2.2.1]; rfl,
    by rw [hc]; have := hh.2.2.2.1; have := h2.2.2.2.1; omega,
    by rw [hsz]; have := hh.2.2.2.2; have := h2.2.2.2.2; omega⟩

/-- Compositional check for `groupX` given pre-checked `sb`, `lamIR`, and `laneX`. -/
private theorem ok_groupX {N ℓ B colB str : ℕ} {g : Lvm6.X.GroupX}
    {Csb Ssb Clm Slm Cln Sln : ℕ}
    (hsb : OkX g.sb Csb Ssb) (hwsb : writesB g.sb Lvm6.X.cRd = false)
    (hlm : OkX (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) Clm Slm) (hwlm : writesB (Lvm6.Subfield32.FD.lamIR N ℓ g.m B) Lvm6.X.cRd = false)
    (hln : OkX (Desc.laneX N ℓ g.m B g.ld) Cln Sln)
    (hwln1 : writesB (Desc.laneX N ℓ g.m B g.ld) Lvm6.X.cLn = false)
    (hwln2 : writesB (Desc.laneX N ℓ g.m B g.ld) Lvm6.X.cRd = false)
    (hnr : g.nr < 2 ^ 64) (hn : g.n < 2 ^ 64) :
    OkX (groupX N ℓ B colB str g)
      (1 + (8 + g.nr * (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
      (1 + ((Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := by
  have hlanes : OkX (lanesX N ℓ g.m B g.ld g.n) (8 + g.n * (Cln + 3)) (Sln + 11) := by
    have := OkX.loopK (c := Lvm6.X.cLn) (n := Lvm6.X.nLn) (K := toWord g.n) (by decide) hwln1 hln
    rwa [toNat_toWord hn] at this
  have hblk1 : OkX (.blk [.const Lvm6.X.rLn 0, .const Lvm6.X.rDs (toWord colB),
      .const Lvm6.X.rSt (toWord str), .const Lvm6.X.nLn (toWord g.n)]) 7 7 := by
    refine ⟨?_, rfl, rfl, by simp [cost, blkSteps], by simp [sizeIR, blkSteps]⟩
    simp +decide [wellFormed, Prim.dst, Lvm6.X.rLn, Lvm6.X.rDs, Lvm6.X.rSt, Lvm6.X.nLn]
  have hblk2 : OkX (.blk [.op .add Lvm6.X.rRd Lvm6.X.rRd cOne]) 1 1 := by
    refine ⟨by decide, rfl, rfl, by decide, by decide⟩
  have hblk0 : OkX (.blk [.const Lvm6.X.nRd (toWord g.nr)]) 1 1 := by
    refine ⟨?_, rfl, rfl, by simp [cost, blkSteps], by simp [sizeIR, blkSteps]⟩
    simp +decide [wellFormed, Prim.dst, Lvm6.X.nRd]
  have hround : OkX (roundL N ℓ B colB str g)
      (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1)
      (Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) :=
    hsb.seq (hlm.seq (hblk1.seq (hlanes.seq hblk2)))
  have hw_round : writesB (roundL N ℓ B colB str g) Lvm6.X.cRd = false := by
    simp only [roundL, lanesX, writesB, hwsb, hwlm, hwln2, Bool.false_or, Bool.or_false,
      List.any_cons, List.any_nil, Prim.dst]
    decide
  have hloop : OkX (.loopK Lvm6.X.cRd Lvm6.X.nRd (toWord g.nr) (roundL N ℓ B colB str g))
      (8 + g.nr * (Csb + (Clm + (7 + ((8 + g.n * (Cln + 3)) + 1 + 1) + 1) + 1) + 1 + 3))
      ((Ssb + (Slm + (7 + ((Sln + 11) + 1 + 1) + 1) + 1) + 1) + 11) := by
    have := OkX.loopK (c := Lvm6.X.cRd) (n := Lvm6.X.nRd) (K := toWord g.nr) (by decide) hw_round hround
    rwa [toNat_toWord hnr] at this
  exact hblk0.seq hloop

private theorem writesB_sbIR {N ℓ B colB str d tS K : ℕ}
    (h1 : writesB (.seq (Lvm6.X.sIR (Lvm6.X.sbPro tS)) (.seq (Lvm6.Subfield32.NTT.wtabNIR N (Lvm6.X.tbA' B ℓ))
      (zeroIR (2 ^ ℓ) (Lvm6.X.flA B ℓ)))) Lvm6.X.cRd = false)
    (h2 : writesB (laneB2 N ℓ B colB str d) Lvm6.X.cRd = false)
    (h3 : writesB (Lvm6.X.scanIR ℓ B d) Lvm6.X.cRd = false) :
    writesB (sbIR N ℓ B colB str d tS K) Lvm6.X.cRd = false := by
  simp only [writesB, Bool.or_eq_false_iff] at h1
  simp only [sbIR, writesB, h1.1, h1.2.1, h1.2.2, h2, h3, Bool.false_or, Bool.or_false]
  decide

private theorem ok_level_comp {i : ℕ} {L : Lvm6.X.LevelX}
    {Ctr Str Cg Sg : ℕ}
    (htr : OkX L.tr Ctr Str)
    (hgs : OkX (groupsX (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str L.gs) Cg Sg) :
    OkX (levelX i L) (Ctr + (1 + Cg + 1) + 1) (Str + (1 + Sg + 1) + 1) := by
  have hblk : OkX (.blk [.const Lvm6.X.rRd 0]) 1 1 := ⟨by decide, rfl, rfl, by decide, by decide⟩
  exact htr.seq (hblk.seq hgs)

private theorem okX_and_w1 {p : XIR} {C S r1 : ℕ}
    (h : (okXB p C S && !writesB p r1) = true) : OkX p C S ∧ writesB p r1 = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨okX_of_okXB h.1, h.2⟩

private theorem okX_and_w2 {p : XIR} {C S r1 r2 : ℕ}
    (h : (okXB p C S && !writesB p r1 && !writesB p r2) = true) :
    OkX p C S ∧ writesB p r1 = false ∧ writesB p r2 = false := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨okX_of_okXB h.1.1, h.1.2, h.2⟩

-- Level 0 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv0 := Desc.LvB Lvm6.X.FDep 0
private abbrev sbH0 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 0)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 0 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 0) (Lvm6.X.flA (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0))))
private abbrev lb0 : XIR := laneB2 (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (Lvm6.XB.dB 0)
private abbrev sc0 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XB.dB 0)
private abbrev lm0 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XB.dB 0 + 3) (Lvm6.XGB.BD 0)
private abbrev ln0 : XIR := Desc.laneX (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XB.dB 0 + 3) (Lvm6.XGB.BD 0)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.ht6 0))

private theorem lv0_tr_ok : OkX lv0.tr 2737807623455 15864 := okX_of_okXB (by decide +kernel)
private theorem lv0_sbH_ok : OkX sbH0 302095185 3081 ∧ writesB sbH0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_lb_ok : OkX lb0 32295093046 801 ∧ writesB lb0 Lvm6.X.bC1 = false ∧ writesB lb0 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv0_sc_ok : OkX sc0 1006632984 56 ∧ writesB sc0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_lm_ok : OkX lm0 4204845175289 21529 ∧ writesB lm0 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv0_ln_ok : OkX ln0 163017248865 7075 ∧ writesB ln0 Lvm6.X.cLn = false ∧ writesB ln0 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

-- Level 1 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv1 := Desc.LvB Lvm6.X.FDep 1
private abbrev sbH1 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 1)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 1 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 1) (Lvm6.X.flA (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1))))
private abbrev lb1 : XIR := laneB2 (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (Lvm6.XGB.dD 1)
private abbrev sc1 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.dD 1)
private abbrev lm1 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.dD 1 + 3) (Lvm6.XGB.BD 1)
private abbrev ln1 : XIR := Desc.laneX (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.dD 1 + 3) (Lvm6.XGB.BD 1)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.ht6 1))

private theorem lv1_tr_ok : OkX lv1.tr 158376973331 9603 := okX_of_okXB (by decide +kernel)
private theorem lv1_sbH_ok : OkX sbH1 151095027 3081 ∧ writesB sbH1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_lb_ok : OkX lb1 15544099603 801 ∧ writesB lb1 Lvm6.X.bC1 = false ∧ writesB lb1 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv1_sc_ok : OkX sc1 503316504 56 ∧ writesB sc1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_lm_ok : OkX lm1 1945632914882 20855 ∧ writesB lm1 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv1_ln_ok : OkX ln1 78460270842 7075 ∧ writesB ln1 Lvm6.X.cLn = false ∧ writesB ln1 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

-- Level 2 shared pieces (each kernel-checked ONCE with exact numeric bounds!)
private abbrev lv2 := Desc.LvB Lvm6.X.FDep 2
private abbrev sbH2 : XIR :=
  .seq (Lvm6.X.sIR (Lvm6.X.sbPro (Lvm6.XGB.tSD 2)))
    (.seq (Lvm6.Subfield32.NTT.wtabNIR (Lvm6.XGB.ht6 2 + 1) (Lvm6.X.tbA' (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2)))
      (zeroIR (2 ^ Lvm6.XGB.ht6 2) (Lvm6.X.flA (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2))))
private abbrev lb2 : XIR := laneB2 (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (Lvm6.XGB.dD 2)
private abbrev sc2 : XIR := Lvm6.X.scanIR (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.dD 2)
private abbrev lm2 : XIR := Lvm6.Subfield32.FD.lamIR (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.dD 2 + 3) (Lvm6.XGB.BD 2)
private abbrev ln2 : XIR := Desc.laneX (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.dD 2 + 3) (Lvm6.XGB.BD 2)
  (Lvm6.X.ldF (Lvm6.XGB.tbD 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.ht6 2))

private theorem lv2_tr_ok : OkX lv2.tr 158376922865 8609 := okX_of_okXB (by decide +kernel)
private theorem lv2_sbH_ok : OkX sbH2 151095027 3081 ∧ writesB sbH2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_lb_ok : OkX lb2 15544091923 801 ∧ writesB lb2 Lvm6.X.bC1 = false ∧ writesB lb2 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)
private theorem lv2_sc_ok : OkX sc2 503316504 56 ∧ writesB sc2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_lm_ok : OkX lm2 1945632868802 20855 ∧ writesB lm2 Lvm6.X.cRd = false := okX_and_w1 (by decide +kernel)
private theorem lv2_ln_ok : OkX ln2 78456555642 7075 ∧ writesB ln2 Lvm6.X.cLn = false ∧ writesB ln2 Lvm6.X.cRd = false := okX_and_w2 (by decide +kernel)

private theorem ok_blk_nil : OkX (.blk []) 1 1 := ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- Structural composition of the five closed facts on `Desc.descBcC` (eliminates monolithic `decide +kernel`). -/
theorem descent_checked :
    wellFormed Desc.descBcC = true ∧ fixed Desc.descBcC = true ∧
    Lvm6.FD.hasOutF Desc.descBcC = false ∧ cost Desc.descBcC 0 ≤ 103000000000000 ∧
    sizeIR Desc.descBcC ≤ 362000 := by
  have hgrp0 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 0 + 1) (Lvm6.XGB.ht6 0) (Lvm6.XGB.BD 0) (Lvm6.XGB.colBD 0) (Lvm6.XGB.strD 0) (grpB0 nr n K))
        (1 + (8 + nr * ((302095185 + (8 + K * (32295093046 + 3) + 1006632984 + 1) + 1) +
          (4204845175289 + (7 + ((8 + n * (163017248865 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (21529 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpB0 nr n K) (ok_sbIR lv0_sbH_ok.1 lv0_lb_ok.1 lv0_lb_ok.2.1 lv0_sc_ok.1 hK)
      (writesB_sbIR lv0_sbH_ok.2 lv0_lb_ok.2.2 lv0_sc_ok.2)
      lv0_lm_ok.1 lv0_lm_ok.2 lv0_ln_ok.1 lv0_ln_ok.2.1 lv0_ln_ok.2.2 hnr hn
  have hgrp1 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 1 + 1) (Lvm6.XGB.ht6 1) (Lvm6.XGB.BD 1) (Lvm6.XGB.colBD 1) (Lvm6.XGB.strD 1) (grpD 1 nr n K))
        (1 + (8 + nr * ((151095027 + (8 + K * (15544099603 + 3) + 503316504 + 1) + 1) +
          (1945632914882 + (7 + ((8 + n * (78460270842 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (20855 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpD 1 nr n K) (ok_sbIR lv1_sbH_ok.1 lv1_lb_ok.1 lv1_lb_ok.2.1 lv1_sc_ok.1 hK)
      (writesB_sbIR lv1_sbH_ok.2 lv1_lb_ok.2.2 lv1_sc_ok.2)
      lv1_lm_ok.1 lv1_lm_ok.2 lv1_ln_ok.1 lv1_ln_ok.2.1 lv1_ln_ok.2.2 hnr hn
  have hgrp2 : ∀ nr n K, nr < 2 ^ 64 → n < 2 ^ 64 → K < 2 ^ 64 →
      OkX (groupX (Lvm6.XGB.ht6 2 + 1) (Lvm6.XGB.ht6 2) (Lvm6.XGB.BD 2) (Lvm6.XGB.colBD 2) (Lvm6.XGB.strD 2) (grpD 2 nr n K))
        (1 + (8 + nr * ((151095027 + (8 + K * (15544091923 + 3) + 503316504 + 1) + 1) +
          (1945632868802 + (7 + ((8 + n * (78456555642 + 3)) + 1 + 1) + 1) + 1) + 1 + 3)) + 1)
        (1 + (((3081 + (801 + 11 + 56 + 1) + 1) +
          (20855 + (7 + ((7075 + 11) + 1 + 1) + 1) + 1) + 1) + 11) + 1) := fun nr n K hnr hn hK =>
    ok_groupX (g := grpD 2 nr n K) (ok_sbIR lv2_sbH_ok.1 lv2_lb_ok.1 lv2_lb_ok.2.1 lv2_sc_ok.1 hK)
      (writesB_sbIR lv2_sbH_ok.2 lv2_lb_ok.2.2 lv2_sc_ok.2)
      lv2_lm_ok.1 lv2_lm_ok.2 lv2_ln_ok.1 lv2_ln_ok.2.1 lv2_ln_ok.2.2 hnr hn
  have hL0 := ok_level_comp (i := 0) lv0_tr_ok
    ((hgrp0 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp0 1 16 8 (by decide) (by decide) (by decide)).seq
        ((hgrp0 1 32 16 (by decide) (by decide) (by decide)).seq
          ((hgrp0 1 64 32 (by decide) (by decide) (by decide)).seq
            ((hgrp0 1 128 64 (by decide) (by decide) (by decide)).seq ok_blk_nil)))))
  have hL1 := ok_level_comp (i := 1) lv1_tr_ok
    ((hgrp1 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp1 1 16 8 (by decide) (by decide) (by decide)).seq
        ((hgrp1 1 32 16 (by decide) (by decide) (by decide)).seq ok_blk_nil)))
  have hL2 := ok_level_comp (i := 2) lv2_tr_ok
    ((hgrp2 2 8 4 (by decide) (by decide) (by decide)).seq
      ((hgrp2 2 32 16 (by decide) (by decide) (by decide)).seq ok_blk_nil))
  have hAll := ok_fillIRBC.seq (hL2.seq (hL1.seq (hL0.seq ok_finXB)))
  exact hAll.mono (by decide) (by decide)

theorem descent_ok : Lvm6.XB.DescOkGB Desc.descBcC where
  wf := (wellFormed_iff _).mp descent_checked.1
  noLoopT := (fixed_iff _).mp descent_checked.2.1
  outs t := outs_zero _ t descent_checked.2.2.1
  cost t := by
    rw [cost_fixed _ _ ((fixed_iff _).mp descent_checked.2.1)]
    exact descent_checked.2.2.2.1.trans (by norm_num)

end Lvm6.Subfield32
end BroadSubfield32Budget
