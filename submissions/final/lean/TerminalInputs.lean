import TerminalParse
import TerminalWire
import Batteries.Tactic.OpenPrivate

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.QSig Lvm.QLink Lvm.Replay
open Lvm.Q2 Lvm.E2V Lvm.Har Lvm.Typed
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
open Lvm6.X Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open Lvm.X (wsAt digW digW_toList)
open private Lvm6.Inner4Ary.Node.kOf_lane4 from InnerNodePlan
open private Packed674.Unified.Terminal.slice from TerminalParse
open private Packed674.Unified.Terminal.digest from TerminalParse
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 30000

variable {q : Stack} {M : Mem} {pub : Nat → K}
attribute [local irreducible] Emit.packet Emit.lane digAt readDigestAt

private theorem k_word (W : Nat → Word) {a n j : Nat} (hj : j < n) :
    FK.ofBF64 (FS.kOfBytes ((wordsBytes (wsAt W a n)).drop (8*j))) =
      ⟨UInt64.ofBitVec (W (a+j))⟩ := by
  have b : j < (wsAt W a n).length := by simpa using hj
  rw [Lvm6.Inner4Ary.Node.kOf_lane4 b (fun i _ => by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]), FK.ofBF64_toBF64]
  simp only [laneK,wsAt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
    Option.map_some,Option.getD_some]

theorem digest_words (c : Cells M q pub) (k : Nat) (hk : k+4 ≤ 119)
    (i : Nat) (hi : i < 4) :
    M.k (sbC + Q.hdrW (k+i)) = digWordK (digAt M.k (11+k)) i := by
  have h : digAt M.k (11+k) = digW (wsAt (Emit.lane q) (11+k) 4) :=
    digAt_eq_digW4 fun j hj => by
      simpa only [sbC,zero_add] using c.lane_eq (11+k+j) (by omega)
  rw [h,digWordK,digW_toList (Lvm.X.length_wsAt _ _ _),k_word _ hi,
    ← c.lane_eq _ (by omega)]
  simp only [Q.hdrW,Q.seedW,← Nat.add_assoc]

private theorem scalar {i : Nat} (hi : i < 45) (p : List UInt8)
    (one : ∀ j < 90, FS.kOfBytes (p.drop (8*j)) = FK.toBF64 (M.k (sbC + Q.hdrW (25+j)))) :
    ev2 M (ld2 (sbC + Q.hdrW (25 + 2*i))) = rdE p (16*i) := by
  rw [rdE,show 16*i=8*(2*i) by omega,show 8*(2*i)+8=8*(2*i+1) by omega,
    one _ (by omega),one _ (by omega)]
  change FE2.toE2 ⟨M.k (sbC + Q.hdrW (25 + 2*i)),M.k (sbC + Q.hdrW (25 + 2*i)+1)⟩ = _
  rw [show sbC + Q.hdrW (25+2*i)+1 = sbC + Q.hdrW (25+(2*i+1)) by
    simp only [Q.hdrW,Nat.add_assoc]]
  rfl

attribute [local irreducible] wordsBytes wsAt FS.kOfBytes rdE

private theorem scalar_data {i : Nat} (hi : i < 45) (p : List UInt8)
    (W : Nat → Word) {n : Nat} (hn : 90 ≤ n)
    (eq : p = wordsBytes (wsAt W (11+25) n))
    (h : ∀ j < 90, W (11+25+j) = (M.k (sbC + Q.hdrW (25+j))).val.toBitVec) :
    ev2 M (ld2 (sbC + Q.hdrW (25 + 2*i))) = rdE p (16*i) := by
  apply scalar hi
  intro j hj
  rw [eq]
  have e := k_word W (a := 11+25) (show j < n by omega)
  rw [h _ hj] at e
  exact congrArg FK.toBF64 e

private theorem acc_slice (q : Stack) : bl ((Emit.packet q).π.extract 200 920) =
      wordsBytes (wsAt (Emit.lane q) (11+25) 90) := by
    rw [bl_extract]
    simpa only [Nat.reduceMul,Nat.reduceSub] using Packed674.Unified.Terminal.slice q 25 90 (by decide)

private theorem bytes_data {i : Nat} (hi : i < 45) (π : ByteArray)
    (W : Nat → Word)
    (eq : bl (π.extract 200 920) = wordsBytes (wsAt W (11+25) 90))
    (h : ∀ j < 90, W (11+25+j) = (M.k (sbC + Q.hdrW (25+j))).val.toBitVec) :
    ev2 M (ld2 (sbC + Q.hdrW (25 + 2*i))) = rdE (π.extract 200 920).data.toList (16*i) :=
  scalar_data hi _ W le_rfl eq h

private theorem cells_data (c : Cells M q pub) (j : Nat) (hj : j < 90) :
    Emit.lane q (11+25+j) = (M.k (sbC + Q.hdrW (25+j))).val.toBitVec := by
  simpa only [Q.hdrW,Q.seedW,← Nat.add_assoc] using (c.lane_eq (11+25+j) (by omega)).symm

theorem acc_pair (c : Cells M q pub) {i : Nat} (hi : i < 45) :
    let p := ((Emit.packet q).π.extract 200 920).data.toList
    ev2 M (ld2 (sbC + Q.hdrW (25 + 2*i))) = rdE p (16*i) := by
  exact bytes_data hi (Emit.packet q).π (Emit.lane q) (acc_slice q) (cells_data c)

private theorem flat : ∀ (xs : List E2), ∀ y : E2, ∀ k < 90,
    (((List.range 44).flatMap fun i => e2WordsFK (xs.getD i 0)) ++ e2WordsFK y).getD k 0 =
      if k < 88 then
        if k % 2 = 0 then FK.ofBF64 (xs.getD (k / 2) 0).re else FK.ofBF64 (xs.getD (k / 2) 0).im
      else if k = 88 then FK.ofBF64 y.re else FK.ofBF64 y.im := by
  intro xs y k hk
  have hflLen : ∀ n, ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).length = 2 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [e2WordsFK]; omega
  have hflGet : ∀ n m, m < 2 * n →
      ((List.range n).flatMap fun i => e2WordsFK (xs.getD i 0)).getD m 0 =
        if m % 2 = 0 then FK.ofBF64 (xs.getD (m / 2) 0).re else FK.ofBF64 (xs.getD (m / 2) 0).im := by
    intro n; induction n with
    | zero => intro _ hm; omega
    | succ n ih =>
      intro m hm
      rw [List.range_succ, List.flatMap_append]
      by_cases hlt : m < 2 * n
      · rw [List.getD_append _ _ _ _ (by rw [hflLen n]; exact hlt)]
        exact ih m hlt
      · rw [List.getD_append_right _ _ _ _ (by rw [hflLen n]; omega), hflLen n]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e2WordsFK]
        have hcases : m = 2 * n ∨ m = 2 * n + 1 := by omega
        rcases hcases with rfl | rfl
        · simp
        · simp [show 2 * n + 1 - 2 * n = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  by_cases h88 : k < 88
  · rw [ite_eq_left h88, List.getD_append _ _ _ _ (by rw [hflLen 44]; omega)]
    exact hflGet 44 k h88
  · rw [ite_eq_right h88, List.getD_append_right _ _ _ _ (by rw [hflLen 44]; omega), hflLen 44]
    have hcases : k = 88 ∨ k = 89 := by omega
    rcases hcases with rfl | rfl <;> simp [e2WordsFK]

theorem acc_words {x : Hdr4}
    (xs : accIn.map (ev2 M) = x.accIn.1) (y : ev2 M accValue = x.accIn.2)
    (j : Nat) (hj : j < 90) :
    M.k (sbC + Q.hdrW (25+j)) = (accWordsOf4 x).getD j 0 := by
  rw [accWordsOf4,flat _ _ _ hj,← xs,← y]
  by_cases h : j < 88
  · have hi : j / 2 < 44 := by omega
    rw [ite_eq_left h]
    have at_i : (accIn.map (ev2 M)).getD (j/2) 0 =
        ev2 M (ld2 (sbC+Q.hdrW (25+2*(j/2)))) := by
      simp only [accIn,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,
        Option.map_some,Option.getD_some]
    rw [at_i]
    by_cases b : j%2 = 0
    · rw [ite_eq_left b,show 2*(j/2) = j by omega]
      rfl
    · rw [ite_eq_right b,show sbC+Q.hdrW (25+j) = sbC+Q.hdrW (25+2*(j/2))+1 by
        unfold Q.hdrW; omega]
      rfl
  · have bh : j = 88 ∨ j = 89 := by omega
    rcases bh with rfl | rfl <;> rfl

structure Inputs (M : Mem) (x : Hdr4) : Prop where
  right : ∀ i < 4, M.k (sbC + Q.hdrW (17+i)) = digWordK x.h i
  left : ∀ i < 4, M.k (sbC + Q.hdrW (13+i)) = digWordK x.c' i
  key : ∀ i < 4, M.k (sbC + Q.hdrW (9+i)) = digWordK x.vk i
  point : accIn.map (ev2 M) = x.accIn.1
  value : ev2 M accValue = x.accIn.2

theorem inputs (c : Cells M q pub) :
    Inputs M (nodeHeader (localHeader M (Emit.packet q).π)) := by
  refine ⟨?_,?_,digest_words c 9 (by decide),?_,?_⟩
  · have d : readDigestAt (Emit.packet q).π 136 = digAt M.k (11+17) :=
      Packed674.Unified.Terminal.digest c 17 (by decide)
    simp only [nodeHeader,localHeader,d]
    exact digest_words c 17 (by decide)
  · have d : readDigestAt (Emit.packet q).π 104 = digAt M.k (11+13) :=
      Packed674.Unified.Terminal.digest c 13 (by decide)
    simp only [nodeHeader,localHeader,d]
    exact digest_words c 13 (by decide)
  · simp only [nodeHeader,localHeader,accIn,List.map_map]
    exact List.map_congr_left fun i hi => acc_pair c (i := i) (by have := List.mem_range.mp hi; omega)
  · exact acc_pair c (i := 44) (by decide)

variable {x : Lvm6.Hdr}

private theorem own_word (c : Cells M q (publicWords x)) (j : Nat) (hj : j < 90) :
    M.k (pbC + 15 + j) = if j < 88 then
      if j%2 = 0 then FK.ofBF64 (x.accIn.1.getD (j/2) 0).re
      else FK.ofBF64 (x.accIn.1.getD (j/2) 0).im
    else if j = 88 then FK.ofBF64 x.accIn.2.re else FK.ofBF64 x.accIn.2.im := by
  rw [Nat.add_assoc,c.input _ (by omega)]
  simp only [publicWords,ite_eq_right (by omega : ¬ 15+j = 0),ite_eq_right (by omega : ¬ 15+j = 1),
    ite_eq_right (by omega : ¬ 15+j = 2),ite_eq_right (by omega : ¬ 15+j < 7),
    ite_eq_right (by omega : ¬ 15+j < 11),ite_eq_right (by omega : ¬ 15+j < 15),
    Nat.add_sub_cancel_left,FK.ofBF64_toBF64]
  exact flat x.accIn.1 x.accIn.2 j hj

theorem own_point (c : Cells M q (publicWords x)) (n : x.accIn.1.length = 44) :
    ownC44.map (ev2 M) = x.accIn.1 := by
  have eq : (List.range 44).map (fun i => x.accIn.1.getD i 0) = x.accIn.1 := by
    apply List.ext_getElem (by simp [n])
    intro i _ h
    simp [List.getElem?_eq_getElem h]
  refine Eq.trans ?_ eq
  simp only [ownC44,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.mp hi
  change FE2.toE2 ⟨M.k (pbC+15+2*i),M.k (pbC+15+2*i+1)⟩ = _
  rw [Nat.add_assoc (pbC+15) (2*i),own_word c _ (by omega),own_word c _ (by omega),
    ite_eq_left (by omega : 2*i < 88),ite_eq_left (by omega : 2*i+1 < 88),
    ite_eq_left (by omega : 2*i%2 = 0),ite_eq_right (by omega : ¬ (2*i+1)%2 = 0),
    show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega]
  rfl

theorem own_value (c : Cells M q (publicWords x)) : ev2 M ownYC44 = x.accIn.2 := by
  change FE2.toE2 ⟨M.k (pbC+15+88),M.k (pbC+15+89)⟩ = _
  rw [own_word c _ (by decide),own_word c _ (by decide)]
  rfl

end Packed674.Unified.Terminal
