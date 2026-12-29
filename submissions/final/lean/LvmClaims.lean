import LvmVCore
import LvmProtoField
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Claims.lean` (formal rev 40f877dc),
-- with, from `Protocol/Verifier/Claims.lean`, `ColumnClaim.stackClaim` (lines 36-39) and the
-- `AllRet` machinery (lines 109-187), and, from `Statement/LeanVmVerifier.lean`, `ringSwitchClaim`
-- (lines 1974-1978), as `LvmClaims` for lvm (WP-2). The rest of `Verifier/Claims` (the claim-list
-- form of the leanISA verifier, `buildLayout_ok`, ...) is leanISA-specific and not ported.


namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.Compile
section
def ColumnClaim.stackClaim (c:ColumnClaim) (layout:Layout):StackClaim :=
  let point:=(layout.placement c.column).stackPoint c.point layout.stackLog
  (fun x ↦ eqEval point x,c.value)
namespace Claims
inductive AllRetI {α:Type} (P:α→Prop):VerifierProgram α→Prop
  | ret {a:α}:P a→AllRetI P (.ret a)
  | fail:AllRetI P .fail
  | read {k:E→VerifierProgram α}:(∀ x,AllRetI P (k x))→AllRetI P (.read k)
  | sample {k:E→VerifierProgram α}:(∀ c,AllRetI P (k c))→AllRetI P (.sample k)
  | grind {b:ℕ} {k:VerifierProgram α}:AllRetI P k→AllRetI P (.grind b k)
  | commit {h w:ℕ} {k:VerifierProgram α}:AllRetI P k→AllRetI P (.commit h w k)
  | query {i:ℕ} {ps:List ℕ} {k:List (List K)→VerifierProgram α} :
      (∀ r,AllRetI P (k r))→AllRetI P (.query i ps k)
abbrev AllRet {α:Type} (p:VerifierProgram α) (P:α→Prop):Prop:=AllRetI P p
theorem AllRet.mono {α:Type} {P Q:α→Prop} (hPQ : ∀ a,P a→Q a) {p:VerifierProgram α}
    (hp:AllRet p P):AllRet p Q:=by
  induction hp with
  | ret h => exact .ret (hPQ _ h)
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih
theorem AllRet.bind {α β:Type} {Q:α→Prop} {P:β→Prop} {f:α→VerifierProgram β}
    (hf : ∀ a,Q a→AllRet (f a) P) (p:VerifierProgram α) (hp:AllRet p Q):AllRet (p.bind f)
        P:=by
  induction hp with
  | ret h => exact hf _ h
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih
end Claims
end
end LeanVM.Protocol.Verifier
namespace LeanVM.Protocol.EndToEnd
open LeanVM.Parameters LeanVM.Protocol.Verifier
section
def boolPoint (μ x:ℕ):List E :=
  (List.range μ).map fun i ↦ if x.testBit i then 1 else 0
def StackClaim.Holds (μ:ℕ) (c:StackClaim) (q:Column μ):Prop :=
  ∑ x:Fin (2 ^ μ),c.1 (boolPoint μ x) * ofK (q.values.getD x 0)=c.2
def IsMultilinearFn (μ:ℕ) (w:List E→E):Prop :=
  ∀ point:List E,point.length=μ →
    w point = ∑ x:Fin (2 ^ μ),w (boolPoint μ x) * eqEval (boolPoint μ x) point
def ColumnClaimsHold (layout:Layout) (cs:List ColumnClaim) (q:Column layout.stackLog) :
    Prop :=
  ∀ c∈cs,StackClaim.Holds layout.stackLog (c.stackClaim layout) q
def ClaimsHoldBy {layout:Layout} (H:ColumnClaim→Column layout.stackLog→Prop)
    (cs:List ColumnClaim) (q:Column layout.stackLog):Prop :=
  ∀ c∈cs,H c q
end
end LeanVM.Protocol.EndToEnd
