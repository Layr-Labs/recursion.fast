import PackedBundle0048Part1
import LvmKeccakRmfeLit
import PackedBundle0059
import LvmNovelBasis
import PackedBundle0046
import Lvm6VSched
import LvmLog
import LvmXLayout
import PackedBundle0041
import LvmCpAmbientStacking
section BroadPackedBundle0078Part1
section ScopeLvmKeccakMultilinear
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
section
def eqAt : List E → ℕ → E
  | [], _ => 1
  | r :: rs, w => (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2)
theorem eqAt_cons (r : E) (rs : List E) (w : ℕ) :
    eqAt (r :: rs) w = (if w % 2 = 1 then r else 1 + r) * eqAt rs (w / 2) := rfl
theorem eqAt_mod : ∀ (pt : List E) (w : ℕ), eqAt pt w = eqAt pt (w % 2 ^ pt.length)
  | [], _ => rfl
  | r :: rs, w => by
    rw [eqAt_cons, eqAt_cons, List.length_cons, pow_succ, mul_comm (2 ^ rs.length) 2,
      Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ← eqAt_mod rs]
theorem eqAt_append : ∀ (a b : List E) (w : ℕ), eqAt (a ++ b) w = eqAt a w * eqAt b (w / 2 ^ a.length)
  | [], b, w => by simp [eqAt]
  | r :: a, b, w => by
    rw [List.cons_append, eqAt_cons, eqAt_cons, eqAt_append a b, List.length_cons, pow_succ,
      Nat.div_div_eq_div_mul, mul_comm (2 ^ a.length) 2, mul_assoc]
theorem eqKernel_append (pt : List E) (r : E) :
    eqKernel (pt ++ [r]) = (eqKernel pt).map (· * (1 + r)) ++ (eqKernel pt).map (· * r) := by
  unfold eqKernel
  rw [List.foldl_concat]
theorem eqKernel_length : ∀ pt : List E, (eqKernel pt).length = 2 ^ pt.length := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton pt r ih =>
    rw [eqKernel_append, List.length_append, List.length_map, List.length_map, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring
theorem getD_map_mul (l : List E) (c : E) (w : ℕ) :
    (l.map (· * c)).getD w 0 = l.getD w 0 * c := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[w]? <;> simp
theorem eqKernel_getD : ∀ (pt : List E) (w : ℕ),
    (eqKernel pt).getD w 0 = if w < 2 ^ pt.length then eqAt pt w else 0 := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil =>
    intro w
    rcases w with _ | w
    · rfl
    · simp [eqKernel, List.getD_eq_getElem?_getD]
  | append_singleton pt r ih =>
    intro w
    have hlen := eqKernel_length pt
    have hp : 2 ^ (pt.length + 1) = 2 ^ pt.length + 2 ^ pt.length := by rw [pow_succ]; ring
    rw [eqKernel_append, List.length_append, List.length_singleton, eqAt_append]
    by_cases hw : w < 2 ^ pt.length
    · rw [List.getD_append _ _ _ _ (by simpa [hlen] using hw), getD_map_mul, ih,
        ite_eq_left hw, ite_eq_left (by (clear * - hw; omega)), Nat.div_eq_of_lt hw]
      simp [eqAt]
    · rw [List.getD_append_right _ _ _ _ (by simp [hlen]; (clear * - hw; omega)), List.length_map, hlen,
        getD_map_mul, ih]
      by_cases hw2 : w < 2 ^ (pt.length + 1)
      · have hq : w / 2 ^ pt.length = 1 := Nat.div_eq_of_lt_le (by (clear * - hw; omega)) (by (clear * - hw2; omega))
        rw [ite_eq_left hw2, hq, ite_eq_left (by (clear * - hw hw2; omega)), eqAt_mod pt w,
          eqAt_mod pt (w - 2 ^ pt.length), ← Nat.mod_eq_sub_mod (by (clear * - hw; omega))]
        simp [eqAt]
      · rw [ite_eq_right hw2, ite_eq_right (by (clear * - hw hw2; omega)), zero_mul]
end
end LeanVM.Protocol.KeccakGkr
end ScopeLvmKeccakMultilinear
section ScopeLvmWhirProg
namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics LeanVM.Protocol.Compile Claims
section
structure WhirStateT where
  target : E
  quad : List E
  folds : List E
  glued : List GluedClaim
def powOK (g : ℕ) (c : E) : Prop := eToNat c < 2 ^ (192 - g)
instance (g : ℕ) (c : E) : Decidable (powOK g c) := by unfold powOK; infer_instance
end
end LeanVM.Protocol.Verifier
end ScopeLvmWhirProg
section ScopeLvmWhirCode
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset
section
structure LevelCode where
  κ : ℕ
  R : ℕ
  h64 : κ + R ≤ 64
  hκ : 1 ≤ κ
  hR : 1 ≤ R
  thr : ℕ
  listMax : ℕ
  mcaMax : ℕ
  facts : CodeFacts (rsCode (domain κ R h64) (2 ^ κ)) (2 ^ κ) thr listMax mcaMax
namespace LevelCode
variable (P : LevelCode)
end LevelCode
variable (P : LevelCode)
theorem bitsToNat_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirCode
section ScopeLvm6VSpec
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def pw (g N : Nat) : Bool := decide (N < 2 ^ (192 - g))
def posList (ht cnt N : Nat) : List Nat := (List.range cnt).map fun j => (N >>> (j * ht)) % 2 ^ ht
def tt : Nat → Bool := fun _ => true
def keepPs : List Nat → Nat → List Nat := fun ps _ => ps
def addPs (ht cnt : Nat) : List Nat → Nat → List Nat := fun ps N => ps ++ posList ht cnt (N % 2 ^ 128)
structure Prims (σ : Type) where
  skip : σ
  seq : σ → σ → σ
  rd : Nat → σ
  draw : (Nat → Bool) → (List Nat → Nat → List Nat) → σ
  cap : Nat → Nat → σ
  reset : σ
  opn : Nat → σ
namespace Prims
variable {σ : Type} (P : Prims σ) (L : List Lev)
def rep (f : σ) : Nat → σ
  | 0 => P.skip
  | m + 1 => P.seq f (rep f m)
def posRest (ht : Nat) : List Nat → σ
  | [] => P.skip
  | c :: cs => P.seq (P.draw tt (addPs ht c)) (posRest ht cs)
def item : Item → σ
  | .E k => P.rep (P.rd 16) k
  | .K k => P.rep (P.rd 8) k
  | .cap i => P.cap (L.getD i default).ht (L.getD i default).wd
  | .G g => P.seq (P.rd 8) (P.draw (pw g) keepPs)
  | .D k => P.rep (P.draw tt keepPs) k
  | .B => P.draw tt keepPs
  | .pos i g =>
    P.seq P.reset (P.seq (P.rd 8) (P.seq (P.draw (pw g) (addPs (L.getD i default).ht ((L.getD i default).cnts.headD 0)))
      (P.posRest (L.getD i default).ht (L.getD i default).cnts.tail)))
  | .open i => P.opn i
def walk : List Item → σ
  | [] => P.skip
  | it :: r => P.seq (P.item L it) (walk r)
end Prims
inductive Val
  | e (x : E)
  | c (x : E)
  | cap (ht w : Nat)
  | rows (i : Nat) (ps : List Nat) (r : List (List K))
abbrev Kt : Type := List Nat → List Val → VerifierProgram Bool
abbrev St : Type := List Nat → List Val → Kt → VerifierProgram Bool
def PS : Prims St where
  skip := fun ps acc k => k ps acc
  seq := fun f g ps acc k => f ps acc fun ps' acc' => g ps' acc' k
  rd := fun _ ps acc k => .read fun x => k ps (.e x :: acc)
  draw := fun chk upd ps acc k => .sample fun c =>
    if chk (LeanVM.Protocol.Verifier.eToNat c) then k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc)
    else .fail
  cap := fun ht w ps acc k => .commit ht w (k ps (.cap ht w :: acc))
  reset := fun _ acc k => k [] acc
  opn := fun i ps acc k => .query i ps fun rows => k ps (.rows i ps rows :: acc)
structure VShape where
  nStar : Nat
  phiVars : Nat
  levs : List Lev
  sched : List Item
def hdrLen (sh : VShape) : Nat := 136 + 16 * sh.phiVars
def magic6 : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x01]
def q06 : List UInt8 := [0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0x00]
def stmtWith (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (x : ByteArray) : Digest :=
  if Lvm.u64At x 8 = 0 then leafS (Lvm.digestAt x 24) (Lvm.u64At x 16)
  else nodeS (Lvm.digestAt x 56) (leafS (Lvm.digestAt x 24) (Lvm.u64At x 16))
def hdrOkWith (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat) (vk c : Digest)
    (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == magic6.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)
def enc6 (x : List UInt8) : List UInt8 := x
theorem enc6_injective : Function.Injective enc6 := fun _ _ h => h
def hdr6 (sh : VShape) (π : Proof) : Option (List UInt8 × List UInt8) :=
  if hdrLen sh ≤ π.size then some (π.data.toList.take (hdrLen sh), π.data.toList.drop (hdrLen sh)) else none
def scheme6V (sh : VShape) (vk : Digest) (dec : List UInt8 → List Val → Bool) : Scheme where
  Stmt := List UInt8
  P := fun x => PS.walk sh.levs sh.sched [] [] fun _ acc => .ret (dec x acc)
  enc := enc6
  enc_inj := enc6_injective
  hdr := hdr6 sh
  ok := fun c x => hdrOkWith leafStmt nodeStmt sh.nStar vk c ⟨x.toArray⟩
  capOf := capOfL sh.levs
  q0 := q06
  q0_short := by decide
  decE := eOfBytes
  decK := kOfBytes
  chal := chalOf
  chal_sum := chalOf_sum
  occ := occL sh.levs
  rw := rwOf sh.sched
  rw_pos := rwOf_pos sh.sched
end Lvm6.V
end ScopeLvm6VSpec
section ScopeLvm6VDrive
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast
inductive NV
  | rd (o w : Nat)
  | draw (a : Digest)
  | cap (ht w : Nat)
  | rows (i : Nat) (ps : List Nat) (wd oc lb : Nat) (os : List Nat)
structure NS where
  off : Nat
  buf : ByteArray
  st : Digest
  caps : List (Nat × Nat × Nat)
  ps : List Nat
  acc : List NV
  nr : Nat
abbrev NStep : Type := NS → (NS → OProg Bool) → OProg Bool
def climbN (π : ByteArray) : Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | 0, d, _, off, k => k d off
  | n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let cur := Lvm.digestBytes (Multiproof.TruncatedMerkle.trimDigest d)
    .query (if q % 2 = 0 then cur ++ π.extract off (off + 32)
      else π.extract off (off + 32) ++ cur)
      fun d' => climbN π n d' (q / 2) (off + 32) k
def capHit (π : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  decide (idx < 2 ^ lv) && decide (Lvm.digestAt π (co + 32 * idx) = top)
def openN (π : ByteArray) (co ht lv lb : Nat) : List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (π.extract off (off + lb)) fun d₀ =>
      climbN π (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openN π co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false
def PN (π : ByteArray) (L : List Lev) : Prims NStep where
  skip := fun ns k => k ns
  seq := fun f g ns k => f ns fun ns' => g ns' k
  rd := fun w ns k =>
    if π.size - ns.off < w then .ret false else
    k { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w), acc := .rd ns.off w :: ns.acc,
                nr := ns.nr + 1 }
  draw := fun chk upd ns k =>
    if 32 + ns.buf.size ≤ queryCap then
      .query (Lvm.digestBytes ns.st ++ ns.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then k { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps N, acc := .draw a :: ns.acc }
        else .ret false
    else .ret false
  cap := fun ht w ns k =>
    if π.size < ns.off + 32 * 2 ^ capOfL L ht w then .ret false else
    k { ns with off := ns.off + 32 * 2 ^ capOfL L ht w,
                buf := ns.buf ++ π.extract ns.off (ns.off + 32 * 2 ^ capOfL L ht w),
                caps := ns.caps ++ [(ns.off, ht, w)], acc := .cap ht w :: ns.acc }
  reset := fun ns k => k { ns with ps := [] }
  opn := fun i ns k =>
    match ns.caps[i]? with
    | none => .ret false
    | some (co, ht, w) =>
      openN π co ht (capOfL L ht w) (8 * min (occL L ht w) w) ns.ps ns.off fun off' os =>
        k { ns with off := off', acc := .rows i ns.ps w (occL L ht w) (8 * min (occL L ht w) w) os :: ns.acc }
def driveN (π : ByteArray) (L : List Lev) (s : List Item) : NStep := (PN π L).walk L s
def q0Q : ByteArray := ⟨q06.toArray⟩
end Lvm6.V
end ScopeLvm6VDrive
end BroadPackedBundle0078Part1
section BroadLvmWhirWeights
section
namespace LeanVM.Protocol.Whir
open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval
section
end
end LeanVM.Protocol.Whir
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.EndToEnd Finset CompPoly CMlPolynomialEval
section
end
end LeanVM.Protocol.Whir.Sound
end BroadLvmWhirWeights
