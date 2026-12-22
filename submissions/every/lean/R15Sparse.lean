-- H19 sparse CC port of #140 Lvm6QCVals, Lvm6QCFinV, Lvm6NodeBuildF and G3R24CC.
import R15Lanes
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace Lvm6.Node.R14
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK Lvm.Typed
open Lvm6.QC Lvm6.BF Lvm6.Node.Dep
variable {c : Ctx} {M : Mem}

def foldG14 (z x : C2) : ℕ → List RndC → List C2 → BM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α >>= fun cc ↦
      mapB (fun u ↦ g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z)) (List.range (min (2 ^ j) ((ls.length + 1) / 2))) >>=
        fun ls' ↦ foldG14 z x j rc.tail ls'

theorem rep_foldG14 (z x : C2) : ∀ (j : ℕ) (rc : List RndC) (ls : List C2), Rep (foldGF14 z x j rc ls) (foldG14 z x j rc ls)
  | 0, _, _ => rep_pure _
  | j + 1, _, _ => rep_bind (rep_lift _) fun _ ↦ rep_bind (rep_mapB (fun _ ↦ rep_lift _) _) fun _ ↦
      rep_foldG14 z x j _ _

theorem hs_foldG14 {z : C2} (hz : ev2 M z = 0) (x : C2) : ∀ (j : ℕ) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs → ∀ (ls : List C2) (F : ℕ → E2),
    (∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n) →
    Hs c M (foldG14 z x j rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) j rs F 0
  | 0, _, _, _, ls, F, hF => hs_pure (hF 0 (by norm_num))
  | j + 1, rc, rs, hrep, ls, F, hF => by
    obtain ⟨ha, hb, ht⟩ := rnds_head hz hrep
    refine hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_bind (hs2_mapB _
      (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) _ fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
      fun ls' hls' ↦ hs_mono (hs_foldG14 hz x j rc.tail rs.tail ht ls'
        (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) fun n hn ↦ ?_) fun r hr ↦ ?_
    · have hu' := lt_of_lt_of_le (List.mem_range.mp hu) (min_le_left _ _)
      rw [hr, hF (2 * u) (by rw [pow_succ]; omega), hF (2 * u + 1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hls' hz]
      by_cases hn' : n < min (2 ^ j) ((ls.length + 1) / 2)
      · rw [getD_range_map _ _ hn']
      · have h0 : ls.length ≤ 2 * n := by omega
        have h1 : ls.length ≤ 2 * n + 1 := by omega
        rw [← hF (2*n) (by rw [pow_succ]; omega), ← hF (2*n+1) (by rw [pow_succ]; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h0, List.getElem?_eq_none h1,
          List.getElem?_range, hn', hz]
    · rw [hr]
      exact congrArg (fun G ↦ foldN (ev2 M x) j rs.tail G 0) (funext fun u ↦ by rw [hcc, ha, hb]; ring)


/-- Removing leading holes changes no reversed word, even on an empty row. -/
theorem revTrim (r : List (Option ℕ)) (s : ℕ) :
    (r.dropWhile Option.isNone).reverse.getD s none = r.reverse.getD s none := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases a with
    | some _ => rfl
    | none =>
      rw [show (none :: r).dropWhile Option.isNone = r.dropWhile Option.isNone from rfl,
        ih, List.reverse_cons]
      by_cases h : s < r.reverse.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none
            (Nat.le_of_not_gt h), List.getElem?_append_right (Nat.le_of_not_gt h)]
        cases s - r.reverse.length <;> rfl

def sparseLanes (zz : Bool) (z : C2) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  if zz then (r.dropWhile Option.isNone).reverse.map fun t ↦ (⟨entC z.re t, z.re⟩ : C2)
  else lanesC false z.re ℓ r

theorem sparseLanes_ok {z : C2} (hz : ev2 M z = 0) (zz : Bool) (ℓ : ℕ)
    (r : List (Option ℕ)) (s : ℕ) (hs : s < 2^ℓ) :
    ev2 M ((sparseLanes zz z ℓ r).getD s z) = Whir.H19.laneRow zz (r.map (lw M)) s := by
  have hzk := kv_re_zero hz
  cases zz
  · simp only [sparseLanes, Bool.false_eq_true, ite_false, lanesC, getD_range_map _ _ hs,
      ev2_laneC hzk]
    rfl
  · let f := fun t ↦ (⟨entC z.re t, z.re⟩ : C2)
    change ev2 M (((r.dropWhile Option.isNone).reverse.map f).getD s z) =
      algebraMap K E2 ((r.map (lw M)).reverse.getD s 0)
    rw [← List.map_reverse, getD_rowsOf, ← revTrim]
    generalize (r.dropWhile Option.isNone).reverse = l
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[s]? with
    | none => exact hz
    | some t => simp only [Option.map_some, Option.getD_some, f, ev2_mk, kv_entC hzk, hzk, algebraMap_E2]

#print axioms rep_foldG14
#print axioms hs_foldG14
#print axioms revTrim
#print axioms sparseLanes_ok
end Lvm6.Node.R14
