import Lvm6VPhiRK
import PackedBundle0205
import PackedBundle0144Part1
import LvmMPXNtt
import PackedBundle0212
import Lvm6FSCert
import PackedBundle0172
import PackedBundle0181
import Lvm6PhiStrF
import Lvm6PhBTyCheck
import Lvm6KMultiShapeB
import PackedBundle0171Part2
import Lvm6WhirProg
section
section ScopeLvm6QKEnd
set_option autoImplicit false
namespace Lvm6.QK.En
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm.Q1
open Lvm6 (Item rep rnd)
open Finset
variable {c : Ctx} {M : Mem}
theorem ev2_of_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by simp [ev2, hz]
theorem ev2_getDz {z : C2} (hz : ev2 M z = 0) (l : List C2) (i : ℕ) :
    ev2 M (l.getD i z) = (l.map (ev2 M)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hz]
theorem ev2_headDz {z : C2} (hz : ev2 M z = 0) (l : List C2) :
    ev2 M (l.headD z) = (l.map (ev2 M)).headD 0 := by
  cases l <;> simp [hz]
theorem getD_range_map {β : Type} (f : ℕ → β) (d : β) {n i : ℕ} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem ev2_dot_range (n : ℕ) (f g : ℕ → C2) :
    (((List.range n).map fun i ↦ (f i, g i)).map fun e ↦ ev2 M e.1 * ev2 M e.2).sum =
      ∑ i ∈ range n, ev2 M (f i) * ev2 M (g i) := by
  rw [List.map_map]
  exact lsum_range' _ n
theorem hsE_mul (a b d : C2) : Hs c M (g2Mul a b d) fun r ↦ ev2 M r = ev2 M a * ev2 M b + ev2 M d :=
  hs_mono (hs_g2Mul a b d) fun _ h ↦ ev2_mul h
theorem hsE_add (a b : C2) : Hs c M (g2Add a b) fun r ↦ ev2 M r = ev2 M a + ev2 M b :=
  hs_mono (hs_g2Add a b) fun _ h ↦ ev2_add h
theorem hsE_one (a : C2) : Hs c M (g2One a) fun r ↦ ev2 M r = 1 + ev2 M a :=
  hs_mono (hs_g2One a) fun _ h ↦ by simp [ev2, h, FE2.toE2_add, FE2.toE2_one]
theorem hsE_sum (s : C2) (cs : List C2) :
    Hs c M (g2Sum s cs) fun r ↦ ev2 M r = ev2 M s + (cs.map (ev2 M)).sum :=
  hs_mono (hs_g2Sum s cs) fun r h ↦ by
    rw [ev2, h, FE2.toE2_add, ev2_sum, List.map_map]
    rfl
theorem hsE_dot (acc : C2) (l : List (C2 × C2)) :
    Hs c M (g2Dot acc l) fun r ↦ ev2 M r = ev2 M acc + (l.map fun e ↦ ev2 M e.1 * ev2 M e.2).sum :=
  hs_mono (hs_g2Dot acc l) fun r h ↦ by
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    rw [ev2, h, FE2.toE2_add, ev2_sum, List.map_map, hm]
    rfl
theorem hsE_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ (l : List α),
    (∀ a ∈ l, Hs c M (f a) fun r ↦ ev2 M r = g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
      hs_bind (hsE_mapB f g l fun b hb ↦ hf b (by simp [hb])) fun rs hrs ↦
        hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])
theorem hsE_eqTab {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (pt : List C2) :
    Hs c M (g2EqTab z [one] pt) fun t ↦ t.map (ev2 M) = eqKernelF (pt.map (ev2 M)) :=
  hs_mono (hs_g2EqTab hz0 [one] pt) fun _ h ↦ eqTab_ev2 hone pt h
theorem chk_of_assert {m t f e : C2} (he : e.val M = m.val M * t.val M + f.val M)
    (hE : e.val M = 0) : ev2 M m * ev2 M t = ev2 M f := by
  have h0 : m.val M * t.val M = f.val M := by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R := FE2)
  simp only [ev2, ← FE2.fe2_mul_eq, h0]
theorem chk_of_add_assert {t f e : C2} (he : e.val M = t.val M + f.val M)
    (hE : e.val M = 0) : ev2 M t = ev2 M f := by
  have h0 : t.val M = f.val M := by
    rw [he] at hE
    linear_combination hE - f.val M * CharTwo.two_eq_zero (R := FE2)
  simp only [ev2, h0]
theorem layEnd_repR' (g : ℕ) : ∀ (n a : ℕ), layEnd (rep n (rnd 2 g)) a = a + 14 * n
  | 0, a => rfl
  | n + 1, a => by
    rw [rep_succ, layEnd_append, layEnd_repR' g n]
    simp only [rnd, layEnd]; ring
def laneFormG (z : C2) (Bc : List C2) (Rf : ℕ → C2) (l : ℕ) : BM C2 :=
  g2Dot z ((lanePairs l).map fun p ↦ (Bc.getD p.1 z, Rf p.2))
def laneWG (β : C2) (tb : List C2) (z : C2) (l : ℕ) : BM C2 :=
  g2Mul β (tb.getD (Lvm.keccakAlong (64 * l) 3 / 64) z) (tb.getD (Lvm.keccakAlong (64 * l) 4 / 64) z) >>=
    fun t ↦ g2Mul β t (tb.getD l z)
def wDataG (z one : C2) (pos : List C2) (β : C2) : BM (List C2 × List C2) :=
  g2EqTab z [one] (pos.take 6) >>= fun ta ↦ g2EqTab z [one] (pos.drop 6) >>= fun tb ↦
    mapB (laneWG β tb z) (List.range 25) >>= fun bc ↦ pure (ta, bc)
def entG (z : C2) (ta bc : List C2) (j : ℕ) : BM C2 :=
  laneFormG z bc (fun k ↦ ta.getD ((j % 64 + k) % 64) z) (j / 64)
def cwG (z : C2) (ta bc : List C2) (bits : List ℕ) : BM C2 :=
  mapB (entG z ta bc) bits >>= fun es ↦ g2Sum z es
def vG (κ : ℕ) (z : C2) (claim : ClaimC) (cwp cwl : C2) : BM C2 :=
  g2Add cwp cwl >>= fun d ↦
  g2Mul (claim.point.getD (κ - 5) z) d cwp >>= fun inner ↦
  g2Sum z claim.mu >>= fun sm ↦
  g2Mul sm inner claim.value
def foldPairsG (r : C2) : List C2 → BM (List C2)
  | a :: b :: rest => g2Add b a >>= fun d ↦ g2Mul d r a >>= fun x ↦
    foldPairsG r rest >>= fun xs ↦ pure (x :: xs)
  | _ => pure []
def mleG : List C2 → List C2 → BM (List C2)
  | cur, [] => pure cur
  | cur, r :: rs => foldPairsG r cur >>= fun nx ↦ mleG nx rs
def rotTabsG (z : C2) (sl ta : List C2) : BM (List C2 × List C2 × List C2) :=
  mapB (fun t ↦ g2Dot z ((List.range 56).map fun i ↦ (sl.getD i z, ta.getD ((i + 8 + t) % 64) z)))
    (List.range 64) >>= fun rh ↦
  mapB (fun t ↦ g2Dot z ((List.range 8).map fun i ↦ (sl.getD (56 + i) z, ta.getD ((i + t) % 64) z)))
    (List.range 64) >>= fun rl ↦
  mapB (fun t ↦ g2Add (rh.getD ((t + 56) % 64) z) (rl.getD ((t + 56) % 64) z)) (List.range 64) >>=
    fun rs ↦ pure (rh, rl, rs)
def treeTotG (z one : C2) (ta bc sl : List C2) (rtop : C2) (ϱ : List C2) : BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] (ϱ.drop 1) >>= fun te ↦
  mapB (fun o ↦ laneFormG z bc (fun k ↦ R.1.getD (k % 64) z) o >>= fun a ↦
    laneFormG z bc (fun k ↦ R.2.1.getD (k % 64) z) (o + 1) >>= fun b ↦ g2Add a b)
    (List.range 8) >>= fun X ↦
  g2Dot z ((List.range 8).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T1 ↦
  g2Dot z ((List.range 4).map fun o ↦ (te.getD o z, X.getD o z)) >>= fun T2 ↦
  g2One rtop >>= fun rtop1 ↦ g2One (ϱ.getD 0 z) >>= fun ϱtop1 ↦
  g2Mul rtop1 ϱtop1 z >>= fun cP ↦
  g2Mul rtop (ϱ.getD 0 z) z >>= fun cL ↦
  g2Mul cP T1 z >>= fun a1 ↦ g2Mul cL T2 a1
def spTotMultiG (z one : C2) (ta bc sl rseg ϱ : List C2) : BM C2 :=
  rotTabsG z sl ta >>= fun R ↦
  g2EqTab z [one] ϱ >>= fun te ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (laneFormG z bc fun k ↦ R.2.2.getD (k % 64) z) (List.range 25) >>= fun LS ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (te.getD (25 * m + l) z, LS.getD l z))) (List.range 8) >>= fun Sm ↦
  g2Dot z ((List.range 8).map fun m ↦ (segs.getD m z, Sm.getD m z))
def slC (R q : ℕ) : List C2 := (List.range 64).map fun i ↦ ld2 (q + 14 * R + 2 * i)
theorem hs_laneFormG {z : C2} (hz : ev2 M z = 0) (Bc : List C2) (Rf : ℕ → C2) (R : ℕ → E2)
    (hR : ∀ k, ev2 M (Rf k) = R k) (l : ℕ) :
    Hs c M (laneFormG z Bc Rf l) fun r ↦ ev2 M r = laneFormF (Bc.map (ev2 M)) R l :=
  hs_mono (hsE_dot _ _) fun r h ↦ by
    rw [h, hz, zero_add, laneForm_pairs, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ ↦ by
      simp only [Function.comp_apply, ev2_getDz hz, hR])
theorem hs_wDataG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (pos : List C2) (β : C2) :
    Hs c M (wDataG z one pos β) fun o ↦ o.1.map (ev2 M) = eqKernelF ((pos.map (ev2 M)).take 6) ∧
      o.2.map (ev2 M) = laneWB (pos.map (ev2 M)) (ev2 M β) := by
  have hz := ev2_of_zero hz0
  unfold wDataG
  refine hs_bind (hsE_eqTab hz0 hone _) fun ta hta ↦ hs_bind (hsE_eqTab hz0 hone _) fun tb htb ↦
    hs_bind (hsE_mapB (laneWG β tb z) (fun l ↦ (eqKernelF ((pos.map (ev2 M)).drop 6)).getD l 0 +
      ev2 M β * ((eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 4 / 64) 0 +
        ev2 M β * (eqKernelF ((pos.map (ev2 M)).drop 6)).getD (Lvm.keccakAlong (64 * l) 3 / 64) 0))
      (List.range 25) fun l _ ↦ ?_) fun bc hbc ↦ hs_pure ⟨by rw [hta, List.map_take], hbc⟩
  rw [List.map_drop] at htb
  unfold laneWG
  refine hs_bind (hsE_mul _ _ _) fun t ht ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr, ht, ev2_getDz hz, htb]
  ring
theorem hs_cwG {z : C2} (hz : ev2 M z = 0) (ta bc : List C2) (a B : List E2)
    (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B) (bits : List ℕ)
    (hb : ∀ j ∈ bits, j < 1600) :
    Hs c M (cwG z ta bc bits) fun r ↦ ev2 M r = cW (linearTransposeF (prodWG (eqAtG a) B)) bits := by
  unfold cwG
  refine hs_bind (hsE_mapB _ (fun j ↦ (linearTransposeF (prodWG (eqAtG a) B)).getD j 0) bits
      fun j hj ↦ hs_mono (hs_laneFormG hz bc _ (fun k ↦ eqAtG a ((j % 64 + k) % 64))
        (fun k ↦ by rw [ev2_getDz hz, hta]; rfl) (j / 64))
        fun r hr ↦ by rw [hr, hbc, lt_posF _ _ (hb j hj)])
    fun es hes ↦ hs_mono (hsE_sum z es) fun r hr ↦ ?_
  rw [hr, hz, zero_add, hes, cW]
theorem hs_vG (κ : ℕ) {z : C2} (hz : ev2 M z = 0) (claim : ClaimC) (cl : KClaim E2)
    (hv : ev2 M claim.value = cl.value) (hmu : claim.mu.map (ev2 M) = cl.mu)
    (hpoint : claim.point.map (ev2 M) = cl.point) (cwp cwl : C2)
    (hp : ev2 M cwp = cW cl.weights cPbits) (hl : ev2 M cwl = cW cl.weights cLbits) :
    Hs c M (vG κ z claim cwp cwl) fun r ↦ ev2 M r = treeV' κ cl := by
  unfold vG
  refine hs_bind (hsE_add _ _) fun d hd ↦
    hs_bind (hsE_mul _ _ _) fun inner hinner ↦
    hs_bind (hsE_sum _ _) fun sm hsm ↦
    hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  simp only [hr, hsm, hinner, hd, hp, hl, hv, ev2_getDz hz, hpoint, hmu, hz, zero_add,
    ← sumF_eq_sum, treeV']
  ring
theorem hs_foldPairsG (r : C2) : ∀ l : List C2,
    Hs c M (foldPairsG r l) fun o ↦ o.map (ev2 M) = foldPairsF (ev2 M r) (l.map (ev2 M))
  | [] => hs_pure rfl
  | [_] => hs_pure rfl
  | a :: b :: rest => hs_bind (hsE_add b a) fun d hd ↦ hs_bind (hsE_mul d r a) fun x hx ↦
      hs_bind (hs_foldPairsG r rest) fun xs hxs ↦ hs_pure (by
        rw [List.map_cons, hxs, hx, hd]
        exact congrArg₂ List.cons (by ring) rfl)
theorem hs_mleG : ∀ (cur pt : List C2), Hs c M (mleG cur pt) fun o ↦
    o.map (ev2 M) = (pt.map (ev2 M)).foldl (fun cur r ↦ foldPairsF r cur) (cur.map (ev2 M))
  | cur, [] => hs_pure rfl
  | cur, r :: rs => hs_bind (hs_foldPairsG r cur) fun nx hnx ↦ hs_mono (hs_mleG nx rs) fun o ho ↦ by
      rw [ho, hnx, List.map_cons, List.foldl_cons]
theorem hs_mle {z : C2} (hz : ev2 M z = 0) (mu pt : List C2) :
    Hs c M (mleG mu pt) fun o ↦
      ev2 M (o.headD z) = multilinearEvalF (mu.map (ev2 M)) (pt.map (ev2 M)) :=
  hs_mono (hs_mleG mu pt) fun o ho ↦ by rw [ev2_headDz hz, ho, multilinearEvalF]
theorem hs_rotTabsG {z : C2} (hz : ev2 M z = 0) (sl ta : List C2) (A : ℕ → E2)
    (hA : ∀ k, ev2 M (ta.getD k z) = A k) :
    Hs c M (rotTabsG z sl ta) fun R ↦
      R.1.map (ev2 M) = (List.range 64).map (rotSumG (uHi (sl.map (ev2 M))) A) ∧
      R.2.1.map (ev2 M) = (List.range 64).map (rotSumG (uLo (sl.map (ev2 M))) A) ∧
      R.2.2.map (ev2 M) = (List.range 64).map (rotSumG (uS (sl.map (ev2 M))) A) := by
  unfold rotTabsG
  refine hs_bind (hsE_mapB _ (rotSumG (uHi (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_hi]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rh hrh ↦
    hs_bind (hsE_mapB _ (rotSumG (uLo (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_dot _ _) fun r hr ↦ by
        rw [hr, hz, zero_add, ev2_dot_range, rot_lo]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hA, ev2_getDz hz]) fun rl hrl ↦
    hs_bind (hsE_mapB _ (rotSumG (uS (sl.map (ev2 M))) A) _ fun t _ ↦
      hs_mono (hsE_add _ _) fun r hr ↦ by
        rw [hr, rot_s, ev2_getDz hz, ev2_getDz hz, hrh, hrl,
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num : (64 : ℕ) > 0)),
          getD_range_map _ _ (Nat.mod_lt (t + 56) (by norm_num : (64 : ℕ) > 0))]) fun rs hrs ↦
    hs_pure ⟨hrh, hrl, hrs⟩
theorem hs_treeTotG {z one : C2} (hz0 : z.val M = 0) (hone : one.val M = 1) (ta bc sl : List C2)
    (a B : List E2) (hta : ta.map (ev2 M) = eqKernelF a) (hbc : bc.map (ev2 M) = B)
    (rtop : C2) (ϱ : List C2) (hϱ : ϱ.length = 4) :
    Hs c M (treeTotG z one ta bc sl rtop ϱ) fun r ↦ ev2 M r =
      ∑ x ∈ range 64, treeWt (ev2 M rtop) ((ϱ.map (ev2 M)).getD 0 0)
        (linearTransposeF (prodWG (eqAtG a) B)) ((ϱ.map (ev2 M)).drop 1) x *
          (sl.map (ev2 M)).getD x 0 := by
  have hz := ev2_of_zero hz0
  have hA : ∀ k, ev2 M (ta.getD k z) = eqAtG a k := fun k ↦ by rw [ev2_getDz hz, hta]; rfl
  have hRf : ∀ (Rc : List C2) (u : ℕ → E2),
      Rc.map (ev2 M) = (List.range 64).map (rotSumG u (eqAtG a)) →
        ∀ k, ev2 M (Rc.getD (k % 64) z) = rotSumG u (eqAtG a) k := fun Rc u h k ↦ by
    rw [ev2_getDz hz, h, getD_range_map _ _ (Nat.mod_lt k (by norm_num : (64 : ℕ) > 0)), rotSum_mod']
  have hϱs : ((ϱ.map (ev2 M)).drop 1).length = 3 := by simp [hϱ]
  unfold treeTotG
  refine hs_bind (hs_rotTabsG hz sl ta _ hA) fun R hR ↦ ?_
  obtain ⟨h1, h2, -⟩ := hR
  refine hs_bind (hsE_eqTab hz0 hone _) fun te hte ↦ ?_
  rw [List.map_drop] at hte
  refine hs_bind (hsE_mapB _ (XF (eqAtG a) B (sl.map (ev2 M))) _ fun o _ ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h1) o) fun x hx ↦
      hs_bind (hs_laneFormG hz bc _ _ (hRf _ _ h2) (o + 1)) fun y hy ↦
      hs_mono (hsE_add x y) fun r hr ↦ by rw [hr, hx, hy, hbc, XF]) fun X hX ↦ ?_
  refine hs_bind (hsE_dot _ _) fun T1 hT1 ↦ hs_bind (hsE_dot _ _) fun T2 hT2 ↦
    hs_bind (hsE_one _) fun rtop1 hrtop1 ↦ hs_bind (hsE_one _) fun ϱtop1 hϱtop1 ↦
    hs_bind (hsE_mul _ _ _) fun cP hcP ↦ hs_bind (hsE_mul _ _ _) fun cL hcL ↦
    hs_bind (hsE_mul _ _ _) fun a1 ha1 ↦ hs_mono (hsE_mul _ _ _) fun r hr ↦ ?_
  have hT1' : ev2 M T1 = ∑ o ∈ range 8, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT1, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX, getD_range_map _ _ (Finset.mem_range.mp ho)]
  have hT2' : ev2 M T2 = ∑ o ∈ range 4, (eqKernelF ((ϱ.map (ev2 M)).drop 1)).getD o 0 *
      XF (eqAtG a) B (sl.map (ev2 M)) o := by
    rw [hT2, hz, zero_add, ev2_dot_range]
    exact Finset.sum_congr rfl fun o ho ↦ by
      rw [ev2_getDz hz, ev2_getDz hz, hte, hX,
        getD_range_map _ _ (show o < 8 by have := Finset.mem_range.mp ho; omega)]
  rw [treeSum _ _ _ _ _ _ hϱs]
  simp only [hr, ha1, hT1', hT2', hcL, hcP, hrtop1, hϱtop1, hz, ev2_getDz hz]
  ring
theorem slC_ev2 (R q : ℕ) : (slC R q).map (ev2 M) = scal M (q + 14 * R) 64 := by
  rw [slC, scal, List.map_map]
  rfl
def treeEndCore (κ q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  cwG z wd.1 wd.2 cPbits >>= fun cwp ↦ cwG z wd.1 wd.2 cLbits >>= fun cwl ↦
  vG κ z claim cwp cwl >>= fun v' ↦
  sc2 8 q v' >>= fun lv ↦
  mleG claim.mu (lv.1.take 4) >>= fun ml ↦
  treeTotG z one wd.1 wd.2 (slC 8 q) (claim.point.getD (κ - 5) z) (lv.1.drop 4) >>= fun tot ↦
  g2Mul (ml.headD z) tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, lv.1.take 4 ++ claim.point.take (κ - 5) ++ lv.1.drop 4 ++ [z], slC 8 q)
def treeEndG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => treeEndCore κ q claim pos β gate
  | .first _ => pure ([], [], [])
theorem treeEndCore_har {κ : ℕ} (q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell)
    (hg : gate.val M = 1) (hw : claim.w = .lt pos β) (hpl : pos.length = 11) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (treeEndCore κ q claim pos β gate) fun o ↦
      Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
        (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s) := by
  obtain ⟨hv, hmu, hpoint, hwts⟩ := hrep
  rw [hw, wOf, batchW_eq (by rw [List.length_map, hpl])] at hwts
  unfold treeEndCore
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz0 ↦ ?_
  have hz := ev2_of_zero hz0
  refine hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz0, add_zero] at hone
  refine hsA_bind (hsA_of_hs (hs_wDataG hz0 hone pos β)) fun wd hwd ↦ ?_
  obtain ⟨hta, hbc⟩ := hwd
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cPbits (by simp [cPbits])))
    fun cwp hcwp ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_cwG hz wd.1 wd.2 _ _ hta hbc cLbits (by simp [cLbits])))
    fun cwl hcwl ↦ ?_
  rw [hwts] at hcwp hcwl
  refine hsA_bind (hsA_of_hs (hs_vG κ hz claim cl hv hmu hpoint cwp cwl hcwp hcwl)) fun v' hv' ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc2_runs (c := c) 2 (by norm_num) 8 q v') (hs_sc2 8 q v')))
    fun lv hlv ↦ ?_
  obtain ⟨hom, homs, -⟩ := hlv
  have hlen : lv.1.length = 8 := by rw [homs, List.length_map, sc2Ans_length]
  have hlen4 : (lv.1.drop 4).length = 4 := by simp [hlen]
  refine hsA_bind (hsA_of_hs (hs_mle hz claim.mu (lv.1.take 4))) fun ml hml ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_treeTotG hz0 hone wd.1 wd.2 (slC 8 q) _ _ hta hbc _ (lv.1.drop 4) hlen4))
    fun tot htot ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e he ↦
    hsA_bind (hsA_g2Assert e gate hg) fun _ hE ↦ hsA_pure ?_
  have hchk := chk_of_assert he hE
  rw [hml, List.map_take, hmu, htot, List.map_drop, List.drop_drop, ev2_getDz hz, hpoint, hwts, slC_ev2] at hchk
  have hgd4 : ((lv.1.map (ev2 M)).drop 4).getD 0 0 = (lv.1.map (ev2 M)).getD 4 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hgd4] at hchk
  intro hpw evs hev
  rw [show layItems treeEndItems q = layItems (rep 8 (rnd 2 2)) q ++
      (layItems [.E 64] (q + 14 * 8) ++ []) by
    rw [treeEndItems, layItems_append, layEnd_repR', List.append_nil]] at hpw hev
  rw [hv'] at hom
  refine runs_bind hom (fun lvv hlvv ↦ runs_bind (runs_e2Reads' M 64 (q + 14 * 8)) fun s hs ↦
    runs_bind' (l₁ := []) (l₂ := []) rfl (runs_require ?_) fun _ _ ↦ runs_pure ⟨?_, ?_, ?_⟩)
    hpw evs hev
  · rw [hlvv.1, hlvv.2, hs]
    exact hchk
  · exact hlvv.1.symm
  · simp only [List.map_append, List.map_take, List.map_drop, List.map_cons, List.map_nil, hpoint, hlvv.1, hz]
  · exact (slC_ev2 8 q).trans hs.symm
theorem treeEnd_har : TreeEndHarStmt treeEndG := by
  intro κ _ q claim gate c M hg _ hex cl hrep
  obtain ⟨pos, β, hw, hpl⟩ := hex
  have e : treeEndG κ q claim gate = treeEndCore κ q claim pos β gate := by
    simp only [treeEndG, hw]
  rw [e]
  exact treeEndCore_har q claim pos β gate hg hw hpl cl hrep
def spEndMultiCore (h q : ℕ) (claim : ClaimC) (pos : List C2) (β : C2) (gate : Cell) :
    BM (List C2 × List C2 × List C2) :=
  g2Zero claim.value >>= fun z ↦ g2One z >>= fun one ↦
  wDataG z one pos β >>= fun wd ↦
  sc2 8 q claim.value >>= fun lv ↦
  spTotMultiG z one wd.1 wd.2 (slC 8 q) (claim.point.drop h) lv.1 >>= fun tot ↦
  g2Add tot lv.2 >>= fun e ↦ g2Assert e gate >>= fun _ ↦
  pure (lv.1, claim.point.take h ++ lv.1, slC 8 q)
def spEndMultiG (h q : ℕ) (claim : ClaimC) (gate : Cell) : BM (List C2 × List C2 × List C2) :=
  match claim.w with
  | .lt pos β => spEndMultiCore h q claim pos β gate
  | .first _ => pure ([], [], [])
end Lvm6.QK.En
end ScopeLvm6QKEnd
section ScopeLvm6QCVals
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
def wMul (c y : K) : K := y * (y + c)
def wStep (i : ℕ) (r : List K) : List K := r.map (wMul (r.getD i 0))
def wRow (n : ℕ) : ℕ → List K
  | 0 => (List.range n).map basisVec
  | i + 1 => wStep i (wRow n i)
theorem length_wRow (n : ℕ) : ∀ i, (wRow n i).length = n
  | 0 => by simp [wRow]
  | i + 1 => by simp [wRow, wStep, length_wRow n i]
theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (d : α) (e : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j e = f (l.getD j d) := by
  simp [List.getD_eq_getElem?_getD, hj]
theorem vanishingAt_zero_idx (a : K) : vanishingAt 0 a = a := by
  simp [vanishingAt]
theorem wRow_getD (n : ℕ) : ∀ i, i ≤ n → ∀ j < n, (wRow n i).getD j 0 = vanishingAt i (basisVec j)
  | 0, _, j, hj => by
    rw [wRow, getD_map_lt _ _ 0 _ (by simpa using hj), vanishingAt_zero_idx]
    simp [List.getD_eq_getElem?_getD, hj]
  | i + 1, hi, j, hj => by
    rw [wRow, wStep, getD_map_lt _ _ 0 _ (by rw [length_wRow]; exact hj), wMul, wRow_getD n i (by omega) j hj,
      wRow_getD n i (by omega) i (by omega), vanishingAt_succ]
    ring
def cW (i : ℕ) : K := (wRow (i + 1) i).getD i 0
theorem cW_eq (i : ℕ) : cW i = vanishingAt i (basisVec i) := wRow_getD (i + 1) i (by omega) i (by omega)
variable {c : Ctx} {M : Mem}
theorem hs2_prod {z : C2} (hz : ev2 M z = 0) : ∀ (acc : C2) (xs : List C2),
    Hs c M (g2Prod z acc xs) (fun r ↦ ev2 M r = ev2 M acc * (xs.map (ev2 M)).prod)
  | acc, [] => hs_pure (by simp)
  | acc, x :: xs => hs_bind (hs2_mul acc x z) fun s hs ↦ hs_mono (hs2_prod hz s xs) fun r hr ↦ by
    rw [hr, hs, hz, add_zero, List.map_cons, List.prod_cons, mul_assoc]
theorem ev2_mk (a b : Cell) : ev2 M ⟨a, b⟩ = (⟨kv M a, kv M b⟩ : E2) := rfl
theorem algebraMap_E2 (w : K) : algebraMap K E2 w = (⟨w, 0⟩ : E2) := rfl
theorem kv_re_zero {z : C2} (hz : ev2 M z = 0) : kv M z.re = 0 := congrArg QuadraticAlgebra.re hz
theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]
def kConst (w : K) (z : C2) : BM C2 := g2Const (FE2.ofK (FK.ofBF64 w)) z
theorem hs_kConst (w : K) (z : C2) : Hs c M (kConst w z) fun r ↦ ev2 M r = algebraMap K E2 w :=
  hs_mono (hs_g2Const _ z) fun _ hr ↦ by
    rw [ev2, hr, FE2.toE2_ofK, FK.toBF64_ofBF64]
    rfl
def wConsts (z : C2) (n : ℕ) : BM (List C2 × List C2) :=
  mapB (fun i ↦ kConst (cW i) z) (List.range n) >>= fun cs ↦
    mapB (fun i ↦ kConst (cW i)⁻¹ z) (List.range n) >>= fun ci ↦ pure (cs, ci)
def ConstsOK (M : Mem) (z : C2) (n : ℕ) (k : List C2 × List C2) : Prop :=
  ∀ i < n, ev2 M (k.1.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i)) ∧
    ev2 M (k.2.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹
theorem hs_wConsts {z : C2} (hz : ev2 M z = 0) (n : ℕ) : Hs c M (wConsts z n) (ConstsOK M z n) :=
  hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)) _ fun i _ ↦ hs_kConst _ z) fun cs hcs ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (cW i)⁻¹) _ fun i _ ↦ hs_kConst _ z) fun ci hci ↦
      hs_pure fun i hi ↦ ⟨by rw [ev2_getDz hcs hz, getD_range_map _ _ hi, cW_eq],
        by rw [ev2_getDz hci hz, getD_range_map _ _ hi, cW_eq]⟩
def vStep (z cc w : C2) : BM C2 := g2Add w cc >>= fun s ↦ g2Mul w s z
def vChain (z : C2) (cs : List C2) : ℕ → ℕ → C2 → BM (List C2)
  | 0, _, w => pure [w]
  | m + 1, i, w => vStep z (cs.getD i z) w >>= fun w' ↦ vChain z cs m (i + 1) w' >>= fun ws ↦
      pure (w :: ws)
theorem hs_vStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (cc w : C2)
    (hc : ev2 M cc = algebraMap K E2 (vanishingAt i (basisVec i)))
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (vStep z cc w) fun r ↦ ev2 M r = algebraMap K E2 (vanishingAt (i + 1) a) :=
  hs_bind (hs2_add w cc) fun s hs ↦ hs_mono (hs2_mul w s z) fun r hr ↦ by
    rw [hr, hs, hz, hw, hc, vanishingAt_succ]
    simp only [map_add, map_mul, map_pow]
    ring
theorem hs_vChain {z : C2} (hz : ev2 M z = 0) (cs : List C2) (N : ℕ)
    (hcs : ∀ i < N, ev2 M (cs.getD i z) = algebraMap K E2 (vanishingAt i (basisVec i))) (a : K) :
    ∀ (m i : ℕ) (w : C2), i + m ≤ N → ev2 M w = algebraMap K E2 (vanishingAt i a) →
    Hs c M (vChain z cs m i w) fun ws ↦
      ∀ j ≤ m, ev2 M (ws.getD j z) = algebraMap K E2 (vanishingAt (i + j) a)
  | 0, _, _, _, hw => hs_pure fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa using hw
  | m + 1, i, w, hm, hw => hs_bind (hs_vStep hz i a _ w (hcs i (by omega)) hw) fun w' hw' ↦
    hs_bind (hs_vChain hz cs N hcs a m (i + 1) w' (by omega) hw') fun ws hws ↦ hs_pure fun j hj ↦ by
      rcases j with _ | j
      · simpa using hw
      · rw [List.getD_cons_succ, hws j (by omega), show i + 1 + j = i + (j + 1) by omega]
def nStep (z ci w : C2) : BM C2 := g2Mul w ci z
theorem hs_nStep {z : C2} (hz : ev2 M z = 0) (i : ℕ) (a : K) (ci w : C2)
    (hc : ev2 M ci = algebraMap K E2 (vanishingAt i (basisVec i))⁻¹)
    (hw : ev2 M w = algebraMap K E2 (vanishingAt i a)) :
    Hs c M (nStep z ci w) fun r ↦ ev2 M r = algebraMap K E2 (normVanishingAt i a) :=
  hs_mono (hs2_mul w ci z) fun r hr ↦ by
    rw [hr, hz, hw, hc, normVanishingAt, map_mul, add_zero]
def novG (z one : C2) (nws : List C2) (s : ℕ) : BM C2 :=
  g2Prod z one (((List.range 64).filter fun i ↦ s.testBit i).map fun i ↦ nws.getD i z)
theorem prod_range_list {R : Type} [CommMonoid R] (f : ℕ → R) : ∀ n,
    ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append, prod_range_list f n]
    simp
theorem sum_range_list {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∀ n,
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, sum_range_list f n]
    simp
theorem prod_map_ite_filter {R : Type} [CommMonoid R] (b : ℕ → Bool) (g : ℕ → R) : ∀ l : List ℕ,
    (l.map fun i ↦ if b i then g i else 1).prod = ((l.filter b).map g).prod
  | [] => rfl
  | x :: l => by
    by_cases h : b x <;> simp [h, prod_map_ite_filter b g l]
theorem hs_novG {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      exact hn i (lt_of_lt_of_le Nat.lt_two_pow_self (le_trans (Nat.ge_two_pow_of_testBit hb) hs.le))
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]
def foldN (x : E2) : ℕ → List (Whir.Rnd E2) → (ℕ → E2) → ℕ → E2
  | 0, _, F => F
  | j + 1, rs, F => foldN x j rs.tail fun u ↦
      F (2 * u + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * u)
theorem bitsToNat_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    bitsToNat (Fin.cons b u : Fin (n + 1) → Bool) = 2 * bitsToNat u + b.toNat := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring
theorem foldRowE_nat (x : E2) {m : ℕ} : ∀ (j : ℕ) (rs : List (Whir.Rnd E2)) (F : ℕ → E2)
    (u : Fin m → Bool),
    Whir.foldRowE x j rs (fun v : Fin (m + j) → Bool ↦ F (bitsToNat v)) u = foldN x j rs F (bitsToNat u)
  | 0, _, _, _ => rfl
  | j + 1, rs, F, u => by
    refine Eq.trans ?_ (foldRowE_nat x j rs.tail (fun n ↦
      F (2 * n + 1) + ((rs.headD default).α + (rs.headD default).β * x) * F (2 * n)) u)
    show Whir.foldRowE x j rs.tail _ u = _
    congr 1
    funext v
    simp only [bitsToNat_cons, Bool.toNat_true, Bool.toNat_false, add_zero]
def zR (z : C2) : RndC := ⟨z, z, z, z, z, z⟩
def foldG (z x : C2) : ℕ → List RndC → List C2 → BM C2
  | 0, _, ls => pure (ls.getD 0 z)
  | j + 1, rc, ls => g2Mul (rc.headD (zR z)).β x (rc.headD (zR z)).α >>= fun cc ↦
      mapB (fun u ↦ g2Mul cc (ls.getD (2 * u) z) (ls.getD (2 * u + 1) z)) (List.range (2 ^ j)) >>=
        fun ls' ↦ foldG z x j rc.tail ls'
theorem rnds_head {z : C2} (hz : ev2 M z = 0) {rc : List RndC} {rs : List (Whir.Rnd E2)}
    (h : RndsRep M rc rs) :
    ev2 M (rc.headD (zR z)).α = (rs.headD default).α ∧ ev2 M (rc.headD (zR z)).β = (rs.headD default).β ∧
      RndsRep M rc.tail rs.tail := by
  unfold RndsRep at h
  cases h with
  | nil => exact ⟨hz, hz, List.Forall₂.nil⟩
  | cons h₁ h₂ =>
    obtain ⟨-, -, -, -, h5, h6⟩ := h₁
    exact ⟨h5, h6, h₂⟩
theorem hs_foldG {z : C2} (hz : ev2 M z = 0) (x : C2) : ∀ (j : ℕ) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs → ∀ (ls : List C2) (F : ℕ → E2),
    (∀ n < 2 ^ j, ev2 M (ls.getD n z) = F n) →
    Hs c M (foldG z x j rc ls) fun r ↦ ev2 M r = foldN (ev2 M x) j rs F 0
  | 0, _, _, _, ls, F, hF => hs_pure (hF 0 (by norm_num))
  | j + 1, rc, rs, hrep, ls, F, hF => by
    obtain ⟨ha, hb, ht⟩ := rnds_head hz hrep
    refine hs_bind (hs2_mul _ x _) fun cc hcc ↦ hs_bind (hs2_mapB _
      (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) _ fun u hu ↦ hs_mono (hs2_mul _ _ _) fun r hr ↦ ?_)
      fun ls' hls' ↦ hs_mono (hs_foldG hz x j rc.tail rs.tail ht ls'
        (fun u ↦ ev2 M cc * F (2 * u) + F (2 * u + 1)) fun n hn ↦ ?_) fun r hr ↦ ?_
    · have hu' := List.mem_range.mp hu
      rw [hr, hF (2 * u) (by rw [pow_succ]; omega), hF (2 * u + 1) (by rw [pow_succ]; omega)]
    · rw [ev2_getDz hls' hz, getD_range_map _ _ hn]
    · rw [hr]
      exact congrArg (fun G ↦ foldN (ev2 M x) j rs.tail G 0) (funext fun u ↦ by rw [hcc, ha, hb]; ring)
def entC (zk : Cell) : Option ℕ → Cell
  | none => zk
  | some a => kc a
def laneC (zz : Bool) (zk : Cell) (r : List (Option ℕ)) (s : ℕ) : C2 :=
  if zz then ⟨entC zk (r.getD (31 - s) none), zk⟩
  else ⟨entC zk (r.getD (2 * s) none), entC zk (r.getD (2 * s + 1) none)⟩
def lanesC (zz : Bool) (zk : Cell) (ℓ : ℕ) (r : List (Option ℕ)) : List C2 :=
  (List.range (2 ^ ℓ)).map (laneC zz zk r)
theorem kv_entC {zk : Cell} (hzk : kv M zk = 0) : ∀ o, kv M (entC zk o) = lw M o
  | none => hzk
  | some _ => rfl
theorem getD_rowsOf (r : List (Option ℕ)) (j : ℕ) : (r.map (lw M)).getD j 0 = lw M (r.getD j none) := by
  rw [show (0 : K) = lw M none from rfl, List.getD_map]
theorem ev2_laneC {zk : Cell} (hzk : kv M zk = 0) (zz : Bool) (r : List (Option ℕ)) (s : ℕ) :
    ev2 M (laneC zz zk r s) = Whir.laneVal zz (r.map (lw M)) s := by
  cases zz
  · simp only [laneC, Whir.laneVal, Bool.false_eq_true, ite_false, ev2_mk, kv_entC hzk, getD_rowsOf]
  · simp only [laneC, Whir.laneVal, ite_true, ev2_mk, kv_entC hzk, getD_rowsOf, hzk, algebraMap_E2]
def valAt (z one : C2) (k : List C2 × List C2) (zz : Bool) (ℓ κ : ℕ) (rc : List RndC) (hi : List C2)
    (pc : Cell) (r : List (Option ℕ)) : BM C2 :=
  vChain z k.1 (max (κ + 1) ℓ - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range (max (κ + 1) ℓ)) >>= fun nws ↦
  mapB (novG z one nws) (List.range ℓ) >>= fun novs ↦
  g2Dot z ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)) >>= fun d ↦
  g2Mul (nws.getD κ z) d z >>= fun hv ↦
  foldG z ⟨pc, z.re⟩ ℓ rc (lanesC zz z.re ℓ r) >>= fun fv ↦
  g2Add fv hv
def valsPre (κ ℓ : ℕ) (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z (max (κ + 1) ℓ) >>= fun k ↦
    pure (z, one, k)
def valsGen (zz : Bool) (_h ℓ κ : ℕ) (rc : List RndC) (hi : List C2) (ps : List Cell)
    (rows : List (List (Option ℕ))) (gate : Cell) : BM (List C2) :=
  valsPre κ ℓ gate >>= fun e ↦
    mapB (fun k ↦ valAt e.1 e.2.1 e.2.2 zz ℓ κ rc hi (ps.getD k gate) (rows.getD k []))
      (List.range ps.length)
noncomputable def valOf (rs : List (Whir.Rnd E2)) (zz : Bool) (ℓ κ : ℕ) (hi : List E2) (a : K)
    (row : List K) : E2 :=
  foldN (algebraMap K E2 a) ℓ rs (Whir.laneVal zz row) 0 +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum
theorem hs_valsPre (κ ℓ : ℕ) (gate : Cell) :
    Hs c M (valsPre κ ℓ gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 (max (κ + 1) ℓ) e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩
theorem hs_valAt {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (zz : Bool) (ℓ κ : ℕ) (hk : ConstsOK M z (max (κ + 1) ℓ) k)
    {rc : List RndC} {rs : List (Whir.Rnd E2)} (hrep : RndsRep M rc rs) (hi : List C2) (pc : Cell)
    (r : List (Option ℕ)) :
    Hs c M (valAt z one k zz ℓ κ rc hi pc r) fun o ↦
      ev2 M o = valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M pc) (r.map (lw M)) := by
  have hzk := kv_re_zero hz
  have hx : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (kv M pc) := by rw [ev2_mk, hzk]; rfl
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [hx, vanishingAt_zero_idx]
  have hn1 : 0 + (max (κ + 1) ℓ - 1) ≤ max (κ + 1) ℓ := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < max (κ + 1) ℓ, ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG hz hone _ nws hn s (lt_of_lt_of_le (List.mem_range.mp hs) (le_max_right _ _)))
    fun novs hnovs ↦ hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_bind (hs_foldG hz _ ℓ rc rs hrep _ (Whir.laneVal zz (r.map (lw M))) fun s hs ↦ ?_)
    fun fv hfv ↦ hs_mono (hs2_add fv hv) fun o ho ↦ ?_
  · rw [lanesC, getD_range_map _ _ hs, ev2_laneC hzk]
  · have hL : ((List.range ℓ).map fun s ↦ (hi.getD s z, novs.getD s z)).map
        (fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range ℓ).map fun s ↦
          (hi.map (ev2 M)).getD s 0 * algebraMap K E2 (novelAt s (kv M pc)) := by
      rw [List.map_map]
      refine List.map_congr_left fun s hs ↦ ?_
      simp only [Function.comp_apply]
      rw [ev2_getDz (l := hi) rfl hz, ev2_getDz hnovs hz, getD_range_map _ _ (List.mem_range.mp hs)]
    rw [ho, hfv, hhv, hz, add_zero, hd, hz, zero_add, hn κ (by omega), hx, hL]
    rfl
theorem ofBits_kToNat (a : K) : K.ofBits (kToNat a) = a := by
  apply BF64.toBitVec_injective
  apply BitVec.eq_of_toNat_eq
  exact kToNat_ofBits a.toBitVec.isLt
theorem domE_apply (h : ℕ) (hh : h ≤ 64) (p : Fin (2 ^ h)) :
    Whir.domE h hh p = algebraMap K E2 (K.ofBits p) := rfl
theorem bitsToNat_lane0 : bitsToNat Whir.lane0 = 0 := by simp [bitsToNat]
theorem eval_highF (κ ℓ : ℕ) (hi : List E2) (a : K) :
    (Whir.highF κ ℓ hi).eval (algebraMap K E2 a) = algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun s ↦ hi.getD s 0 * algebraMap K E2 (novelAt s a)).sum := by
  rw [Whir.highF, Whir.vanNF, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_normVanishing, Polynomial.eval_finsetSum, sum_range_list]
  congr 1
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    eval_novel]
theorem valsE_eq (zz : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2))
    (hi : List E2) (ps : Fin t → Fin (2 ^ h)) (rows : List (List K)) (k : Fin t) :
    Whir.valsE zz h ℓ κ hh rs hi ps rows k =
      valOf rs zz ℓ κ hi (K.ofBits (ps k)) (Whir.rowAt rows k) := by
  rw [Whir.valsE, valOf, CharTwo.sub_eq_add, domE_apply,
    foldRowE_nat _ ℓ rs (Whir.laneVal zz (Whir.rowAt rows k)), bitsToNat_lane0, eval_highF]
theorem valsEHar : ValsEStmt valsGen := by
  intro zz h ℓ κ hh t c M rc rs hrep hi ps rows gate _
  refine hsA_of_hs (hs_bind (hs_valsPre κ ℓ gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ valOf rs zz ℓ κ (hi.map (ev2 M)) (kv M (ps.getD k gate))
    ((rows.getD k []).map (lw M))) _ fun k _ ↦ hs_valAt hz hone e.2.2 zz ℓ κ hk hrep hi _ _)
    fun cs hcs p hp ↦ ?_
  have hlen : ps.length = t := by simpa [posOf] using congrArg List.length hp
  rw [hcs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [valsE_eq, ← hpk, ofBits_kToNat, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : k < ps.length), Option.getD_some]
  congr 1
  show _ = (rows.map (·.map (lw M))).getD k []
  rw [show ([] : List K) = (([] : List (Option ℕ)).map (lw M)) from rfl, List.getD_map]
end Lvm6.QC
end ScopeLvm6QCVals
end
section
section ScopeLvm6QKLay
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters (E2)
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm.Q1 (iotaPos)
open Lvm6 (Item rep rnd)
variable {c : Ctx} {M : Mem}
abbrev lA (q : ℕ) : ℕ := layEnd [.E 47] q
abbrev lB (q : ℕ) : ℕ := layEnd [.G 6] (lA q)
abbrev lC (κ q : ℕ) : ℕ := layEnd (rep (κ - 4) (rnd 2 2)) (lB q)
abbrev lD (κ q : ℕ) : ℕ := layEnd (rep 11 (rnd 3 2)) (lC κ q)
abbrev lE (κ q : ℕ) : ℕ := layEnd [.E 3] (lD κ q)
theorem lay_layer (κ : ℕ) : P18.layerTape κ =
    [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++ (rep 11 (rnd 3 2) ++ ([.E 3] ++ [.G 2])))) := by
  simp only [Lvm6.Shape.layerTape, List.append_assoc]
  rfl
theorem runs_require' {c : Prop} {inst : Decidable c} (hc : c) :
    Runs M [] (@LeanVM.Protocol.Compile.VerifierProgram.require c inst) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [LeanVM.Protocol.Compile.VerifierProgram.require, hc,
      LeanVM.Protocol.Compile.VerifierProgram.after], trivial⟩
theorem runs_layerTail (M : Mem) (cl : KClaim E2) (s : E2) (pt' lpv : List E2) (fin : E2) (r : ℕ)
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF s) * ev2 M (ld2 r) + (sumF (instWeightsF s) + ev2 M (ld2 (r + 2))) *
        ev2 M (ld2 (r + 4))) = fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (layerTailE2N cl s pt' (lpv, fin))
      (fun cl' ↦ cl' = ⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))), instWeightsF s, pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩) := by
  have e : scal M r 3 = [ev2 M (ld2 r), ev2 M (ld2 (r + 2)), ev2 M (ld2 (r + 4))] := by
    simp [scal, List.range_succ]
  unfold layerTailE2N
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht, e]
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl
theorem runs_layer6 (M : Mem) (κ step q : ℕ) (cl : KClaim E2)
    (hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value)
    (v1 : E2) (pt' : List E2)
    (hpack : Runs M (layItems (rep (κ - 4) (rnd 2 2)) (lB q))
      (packRoundsN gC3 cl.point (polyEvalF (scal M q 47) (ev2 M (ld2 (lA q + 1)))))
      (fun res ↦ res.1 = v1 ∧ res.2 = pt'))
    (lpv : List E2) (fin : E2)
    (hsc : Runs M (layItems (rep 11 (rnd 3 2)) (lC κ q)) (sumcheckE2 gC3 v1 4 (List.replicate 11 none))
      (fun res ↦ res.1 = lpv ∧ res.2 = fin))
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4))) = fin) :
    Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl) (fun cl' ↦ cl' =
      ⟨ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) * (ev2 M (ld2 (lD κ q + 2)) +
        ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4))), instWeightsF (ev2 M (ld2 (lA q + 1))),
        pt', linearTransposeF (batchWF lpv (ev2 M (ld2 (lE κ q + 1))))⟩) := by
  rw [lay_layer]
  simp only [layItems_append]
  unfold layer6
  refine runs_bind (runs_e2Reads' M 47 q) fun product hprod ↦ ?_
  subst hprod
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hA) fun _ _ ↦ ?_
  refine runs_bind (runs_e2Sample' M (by norm_num) _) fun s hs ↦ ?_
  subst hs
  refine runs_bind hpack fun vp hvp ↦ ?_
  rw [hvp.1, hvp.2]
  refine runs_bind hsc fun lv hlv ↦ ?_
  obtain rfl : lv = (lpv, fin) := Prod.ext hlv.1 hlv.2
  exact runs_layerTail M cl (ev2 M (ld2 (lA q + 1))) pt' lpv fin (lD κ q) hB
theorem hs_eqRounds6_len : ∀ (q : ℕ) (value : C2) (rs : List C2),
    Hs c M (eqRounds6 q value rs) fun o ↦ o.2.length = rs.length
  | _, _, [] => hs_pure rfl
  | q, value, r :: rs => hs_bind (hs_eqRound6 q value r) fun rc _ ↦
    hs_bind (hs_eqRounds6_len (q + 14) rc.2 rs) fun res hres ↦ hs_pure (by simp [hres])
theorem hs_sc4_len : ∀ (R q : ℕ) (claim : C2), Hs c M (sc4 R q claim) fun o ↦ o.1.length = R
  | 0, _, _ => hs_pure rfl
  | R + 1, q, claim => hs_bind (hs_sc4Round q claim) fun rc _ ↦
    hs_bind (hs_sc4_len R (q + 16) rc.2) fun res hres ↦ hs_pure (by simp [hres])
def layBody (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let prodC := (List.range 47).map fun k ↦ ld2 (q + 2 * k)
  let s := ld2 (lA q + 1)
  let t0 := ld2 (lD κ q)
  let t1 := ld2 (lD κ q + 2)
  let t2 := ld2 (lD κ q + 4)
  let β := ld2 (lE κ q + 1)
  projG z claim.mu prodC >>= fun proj ↦
  iotaT z step fs >>= fun iota ↦
  g2Sum z claim.mu >>= fun sm ↦ g2Mul iota sm proj >>= fun e1 ↦ g2Add e1 claim.value >>= fun e1' ↦
  g2Assert e1' gate >>= fun _ ↦
  instG z one s >>= fun mu' ↦ g2Sum z mu' >>= fun kap ↦
  hornerG z s prodC >>= fun v0 ↦
  eqRounds6 (lB q) v0 claim.point >>= fun vp ↦
  sc4 11 (lC κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2Mul kap t0 z >>= fun kt0 ↦ g2Add kap t1 >>= fun k1 ↦ g2Mul k1 t2 kt0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', mu', vp.2, .lt lc.1 β⟩
abbrev LtS (w : WRep) : Prop := ∃ pos β, w = .lt pos β ∧ pos.length = 11
theorem layBody_har (κ : ℕ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) (fs : List C2)
    (hfs : fs.map (ev2 M) = (List.range 7).map fun i ↦ cl.weights.getD (iotaPos i) 0)
    (dotG : List C2 → BM C2)
    (hdot : ∀ lp : List C2, lp.length = 11 → Hs c M (dotG lp) fun d ↦
      ev2 M d = dotF ((eqKernelF (lp.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights) :
    HsA c M (layBody κ step q claim gate z one fs dotG) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  obtain ⟨hv, hmu, hpt', -⟩ := hrep
  have hz' := ev2_zero hz
  have hprod : ((List.range 47).map fun k ↦ ld2 (q + 2 * k)).map (ev2 M) = scal M q 47 := by
    rw [List.map_map]
    rfl
  unfold layBody
  refine hsA_bind (hsA_of_hs (hs_projG hz claim.mu _ cl hmu _ hprod)) fun proj hproj ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_iotaT hz step hstep fs cl.weights hfs)) fun iota hiota ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_sum _ _)) fun sm hsm ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun e1 he1 ↦
    hsA_bind (hsA_of_hs (hs_g2Add _ _)) fun e1' he1' ↦
    hsA_bind (hsA_g2Assert e1' gate hg) fun _ hE1 ↦ ?_
  have hA : projectedF cl (scal M q 47) + iotaSF Shape.tape κ step cl * sumF cl.mu = cl.value := by
    have h0 : e1.val M = claim.value.val M := by
      rw [he1'] at hE1
      linear_combination hE1 - claim.value.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M e1 = ev2 M claim.value := by simp only [ev2, h0]
    rw [iotaSF_tape κ step cl (by rw [← hpt', List.length_map, hpt]), ← hproj, ← hiota,
      ← hv, sumF_eq_sum, ← hmu, ← h1, he1, hsm, hz']
    ring
  refine hsA_bind (hsA_of_hs (hs_instG hz hone _)) fun mu' hmu' ↦
    hsA_bind (hsA_of_hs (hs2_sum _ _)) fun kap hkap ↦
    hsA_bind (hsA_of_hs (hs_hornerG hz _ _)) fun v0 hv0 ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (eqRounds6_runs (c := c) gC3 (by norm_num) (lB q) v0 claim.point)
    (hs_eqRounds6_len _ _ _))) fun vp ⟨hvp, hvpl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_and (sc4_runs (c := c) gC3 (by norm_num) 11 (lC κ q) vp.1)
    (hs_sc4_len _ _ _))) fun lc ⟨hlc, hlcl⟩ ↦ ?_
  refine hsA_bind (hsA_of_hs (hdot lc.1 hlcl)) fun dot hdt ↦ ?_
  refine hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun kt0 hkt0 ↦
    hsA_bind (hsA_of_hs (hs2_add _ _)) fun k1 hk1 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun m hm ↦
    hsA_bind (hsA_of_hs (hs_g2Mul _ _ _)) fun e2 he2 ↦
    hsA_bind (hsA_g2Assert e2 gate hg) fun _ hE2 ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun tt htt ↦
    hsA_bind (hsA_of_hs (hs2_mul _ _ _)) fun v' hv' ↦ hsA_pure ?_
  have hB : dotF ((eqKernelF (lc.1.map (ev2 M))).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) * ev2 M (ld2 (lD κ q)) +
        (sumF (instWeightsF (ev2 M (ld2 (lA q + 1)))) + ev2 M (ld2 (lD κ q + 2))) *
          ev2 M (ld2 (lD κ q + 4))) = ev2 M lc.2 := by
    have h0 : dot.val M * m.val M = lc.2.val M := by
      rw [he2] at hE2
      linear_combination hE2 - lc.2.val M * CharTwo.two_eq_zero (R := FE2)
    have h1 : ev2 M dot * ev2 M m = ev2 M lc.2 := by simp only [ev2, ← FE2.fe2_mul_eq, h0]
    rw [← h1, hdt, hm, hk1, hkt0, hkap, hz', hmu', sumF_eq_sum]
    ring
  rw [hpt, hpt', hv0, hprod] at hvp
  refine runs_mono (runs_layer6 M κ step q cl hA _ _ hvp _ _ hlc hB) fun cl' hcl' ↦ ?_
  subst hcl'
  refine ⟨⟨?_, hmu', rfl, rfl⟩, by show vp.2.length = κ - 4; rw [hvpl, hpt], lc.1, _, rfl, hlcl⟩
  show ev2 M v' = ev2 M (ld2 (lD κ q)) + ev2 M (ld2 (lE κ q + 1)) *
    (ev2 M (ld2 (lD κ q + 2)) + ev2 M (ld2 (lE κ q + 1)) * ev2 M (ld2 (lD κ q + 4)))
  rw [hv', htt]
  ring
def layW (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBody κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBody κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate
def layer6G (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layW κ step q claim gate z one claim.w
theorem layer6G_har' (κ : ℕ) (_hκ : 5 ≤ κ) (step : ℕ) (hstep : step < 24) (q : ℕ) (claim : ClaimC)
    (gate : Cell) (hg : gate.val M = 1) (hpt : claim.point.length = κ - 4) (cl : KClaim E2)
    (hrep : ClaimRep M claim cl) :
    HsA c M (layer6G κ step q claim gate) fun o ↦
      Runs M (layItems (P18.layerTape κ) q) (layer6 κ step cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) := by
  unfold layer6G
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  have hw := hrep.2.2.2
  cases hcw : claim.w with
  | first rl =>
    simp only [hcw, wOf] at hw
    simp only [layW]
    refine hsA_bind (hsA_of_hs (hs_tab hz hone rl)) fun B hB ↦
      hsA_bind (hsA_of_hs (hs_firstIotaG hz B _ hB)) fun fs hfs ↦ ?_
    refine layBody_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
      hs_mono (hs_firstDotG hz hone B _ hB lp hlp) fun d hd ↦ ?_
    · rw [hfs, ← hw, firstW_eq]
    · rw [hd, ← hw, firstW_eq]
  | lt pos β =>
    simp only [hcw, wOf] at hw
    simp only [layW]
    split_ifs with hl
    · have hW : cl.weights = linearTransposeF (Lvm.Q1.prodWG (Lvm.Q1.eqAtG ((pos.map (ev2 M)).take 6))
          (laneWB (pos.map (ev2 M)) (ev2 M β))) := by
        rw [← hw, batchW_eq (p := pos.map (ev2 M)) (by simp [hl])]
      refine hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun eL heL ↦
        hsA_bind (hsA_of_hs (hs_laneWG hz β pos eL heL)) fun B hB ↦
        hsA_bind (hsA_of_hs (hs_tab hz hone _)) fun A hA ↦
        hsA_bind (hsA_of_hs (hs_ltIotaG hz B _ hB A _ hA)) fun fs hfs ↦ ?_
      refine layBody_har κ step hstep q claim gate hg hpt cl hrep hz hone fs ?_ _ fun lp hlp ↦
        hs_mono (hs_ltDotG hz hone B _ hB (pos.take 6) (by simp [hl]) lp hlp) fun d hd ↦ ?_
      · rw [hfs, hW, List.map_take]
      · rw [hd, hW, List.map_take]
    · exact hsA_failG hone hg
def laysG (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6G κ step q claim gate >>= fun o ↦ laysG κ steps (layEnd (P18.layerTape κ) q) o gate
def layers6G (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC := laysG κ (List.range 24) q claim gate
theorem laysG_runs (κ : ℕ) (hκ : 5 ≤ κ) : ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC) (gate : Cell),
    (∀ s ∈ steps, s < 24) → gate.val M = 1 → claim.point.length = κ - 4 →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (laysG κ steps q claim gate) fun o ↦
          Runs M (layItems (rep steps.length (P18.layerTape κ)) q) (layers6 κ steps cl)
            (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ (LtS claim.w ∨ steps ≠ [] → LtS o.w))
  | [], _, _, _, _, _, hpt, _, hrep =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, cl, hrep => by
    simp only [laysG]
    refine hsA_bind (layer6G_har' κ hκ step (hs step (by simp)) q claim gate hg hpt cl hrep) fun o ho ↦ ?_
    have hrest : HsA c M (laysG κ steps (layEnd (P18.layerTape κ) q) o gate) fun o2 ↦
        ∀ cl', (ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) →
          Runs M (layItems (rep steps.length (P18.layerTape κ)) (layEnd (P18.layerTape κ) q))
            (layers6 κ steps cl')
            (fun cl'' ↦ ClaimRep M o2 cl'' ∧ o2.point.length = κ - 4 ∧
              (LtS claim.w ∨ step :: steps ≠ [] → LtS o2.w)) := by
      intro p hh ha cl' ⟨h1, h2, h3⟩
      exact runs_mono (laysG_runs κ hκ steps _ o gate (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg h2
        cl' h1 p hh ha) fun _ ⟨r1, r2, r3⟩ ↦ ⟨r1, r2, fun _ ↦ r3 (Or.inl h3)⟩
    refine hsA_mono hrest fun o2 h2 ↦ ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [layers6]
    exact runs_bind ho fun cl' hcl' ↦ h2 cl' hcl'
theorem layers6G_runs (κ : ℕ) (hκ : 5 ≤ κ) (q : ℕ) (claim : ClaimC) (gate : Cell) (hg : gate.val M = 1)
    (hpt : claim.point.length = κ - 4) (cl : KClaim E2) (hrep : ClaimRep M claim cl) :
    HsA c M (layers6G κ q claim gate) fun o ↦
      Runs M (layItems (rep 24 (P18.layerTape κ)) q) (layers6 κ (List.range 24) cl)
        (fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 4 ∧ LtS o.w) :=
  hsA_mono (laysG_runs κ hκ (List.range 24) q claim gate (fun _ hs ↦ List.mem_range.mp hs) hg hpt cl hrep)
    fun _ h ↦ runs_mono h fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3 (Or.inr (by simp))⟩
abbrev lCB (κ q : ℕ) : ℕ := layEnd (rep (κ + 3) (rnd 2 2)) q
abbrev lDB (κ q : ℕ) : ℕ := layEnd (rep 11 (rnd 3 2)) (lCB κ q)
abbrev lEB (κ q : ℕ) : ℕ := layEnd [.E 3] (lDB κ q)
theorem runs_layerTailB (M : Mem) (cl : KClaim E2) (pt' lpv : List E2) (fin : E2) (r : ℕ)
    (hB : dotF ((eqKernelF lpv).take LeanVM.Protocol.Verifier.keccakBits) cl.weights *
      (ev2 M (ld2 r) + (1 + ev2 M (ld2 (r + 2))) * ev2 M (ld2 (r + 4))) = fin) :
    Runs M (layItems [.E 3] r ++ layItems [.G 2] (layEnd [.E 3] r)) (Lvm6.KB.layerTailB cl pt' (lpv, fin))
      (fun cl' ↦ cl' = ⟨ev2 M (ld2 r) + ev2 M (ld2 (layEnd [.E 3] r + 1)) * (ev2 M (ld2 (r + 2)) +
        ev2 M (ld2 (layEnd [.E 3] r + 1)) * ev2 M (ld2 (r + 4))), [], pt',
        linearTransposeF (batchWF lpv (ev2 M (ld2 (layEnd [.E 3] r + 1))))⟩) := by
  have e : scal M r 3 = [ev2 M (ld2 r), ev2 M (ld2 (r + 2)), ev2 M (ld2 (r + 4))] := by
    simp [scal, List.range_succ]
  unfold Lvm6.KB.layerTailB
  refine runs_bind (runs_e2Reads' M 3 r) fun t ht ↦ ?_
  rw [ht, e]
  refine runs_bind' (l₁ := []) (List.nil_append _).symm (runs_require' hB) fun _ _ ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Sample' M (by norm_num) _)
    fun β hβ ↦ runs_pure ?_
  subst hβ
  rfl
def layBodyMulti (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) (fs : List C2)
    (dotG : List C2 → BM C2) : BM ClaimC :=
  let t0 := ld2 (lDB κ q)
  let t1 := ld2 (lDB κ q + 2)
  let t2 := ld2 (lDB κ q + 4)
  let β := ld2 (lEB κ q + 1)
  iotaMultiG z one κ step claim.point fs >>= fun iota ↦
  g2Add claim.value iota >>= fun v0 ↦
  eqRounds6 q v0 claim.point >>= fun vp ↦
  sc4 11 (lCB κ q) vp.1 >>= fun lc ↦
  dotG lc.1 >>= fun dot ↦
  g2One t1 >>= fun t1' ↦ g2Mul t1' t2 t0 >>= fun m ↦
  g2Mul dot m lc.2 >>= fun e2 ↦ g2Assert e2 gate >>= fun _ ↦
  g2Mul β t2 t1 >>= fun tt ↦ g2Mul β tt t0 >>= fun v' ↦
  pure ⟨v', [], vp.2, .lt lc.1 β⟩
def layWMulti (κ step q : ℕ) (claim : ClaimC) (gate : Cell) (z one : C2) : WRep → BM ClaimC
  | .first rl =>
    g2EqTab z [one] rl >>= fun B ↦ firstIotaG z B >>= fun fs ↦
      layBodyMulti κ step q claim gate z one fs (firstDotG z one B)
  | .lt pos β =>
    if pos.length = 11 then
      g2EqTab z [one] (pos.drop 6) >>= fun eL ↦ laneWG z β eL >>= fun B ↦
      g2EqTab z [one] (pos.take 6) >>= fun A ↦ ltIotaG z B A >>= fun fs ↦
        layBodyMulti κ step q claim gate z one fs (ltDotG z one B (pos.take 6))
    else failG claim one gate
def layer6MultiG (κ step q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  g2Zero (ld2 q) >>= fun z ↦ g2One z >>= fun one ↦ layWMulti κ step q claim gate z one claim.w
def laysMultiG (κ : ℕ) : List ℕ → ℕ → ClaimC → Cell → BM ClaimC
  | [], _, claim, _ => pure claim
  | step :: steps, q, claim, gate =>
    layer6MultiG κ step q claim gate >>= fun o ↦
      laysMultiG κ steps (layEnd (Lvm6.KB.layerItemsB κ) q) o gate
def layers6MultiG (κ q : ℕ) (claim : ClaimC) (gate : Cell) : BM ClaimC :=
  laysMultiG κ (List.range 3) q claim gate
end Lvm6.QK
end ScopeLvm6QKLay
section ScopeLvm6VPhiReg
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 TyInst6 typedPhase6 regSumW)
def regTermF (r X : List FE2) (w : ℕ → ℕ) (reg : YReg) : FE2 :=
  let l := reg.log
  let wb := w reg.base
  if l ≤ r.length ∧ l ≤ X.length ∧ reg.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    eqAtF (r.drop l) (reg.base / 2 ^ l) * eqAtF (X.drop l) (wb / 2 ^ l) * (wPre (r.take l) (X.take l) (2 ^ l)).1
  else ((List.range (2 ^ l)).map fun i => eqAtF r (reg.base + i) * eqAtF X (w (reg.base + i))).sum
end Lvm6.V
end ScopeLvm6VPhiReg
section ScopeLvm6QKTree
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c : Ctx} {M : Mem}
theorem runs_and {β : Type} {lay : List LEv} {p : VerifierProgram β} {P Q : β → Prop}
    (hP : Runs M lay p P) (hQ : Runs M lay p Q) : Runs M lay p fun b ↦ P b ∧ Q b := fun hp evs he ↦ by
  obtain ⟨o1, h1, hP1⟩ := hP hp evs he
  obtain ⟨o2, h2, hQ2⟩ := hQ hp evs he
  rw [h1] at h2
  cases h2
  exact ⟨o1, h1, hP1, hQ2⟩
theorem hsA_forall {α ι : Type} {g : BM α} {R : ι → Prop} {Q : ι → α → Prop}
    (h : ∀ i, R i → HsA c M g (Q i)) : HsA c M g fun o ↦ ∀ i, R i → Q i o :=
  fun p hh ha i hi ↦ h i hi p hh ha
theorem treeItems_split (κ : ℕ) :
    treeItems κ = headItems κ ++ (rep 24 (P18.layerTape κ) ++ treeEndItems) := by
  simp only [treeItems, Shape.treePart, ↓reduceIte, Shape.keccakCoreTape, headItems,
    treeEndItems, List.cons_append, List.nil_append, List.append_assoc,
    show κ - 1 - 1 = κ - 2 by omega]
  rfl
def claim0 (value : C2) (mu inst rlane : List C2) : ClaimC := ⟨value, mu, inst.drop 4, .first rlane⟩
theorem claim0_rep (value : C2) (mu inst rlane : List C2) (out : List E2)
    (hmu : mu.map (ev2 M) = (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).mu)
    (hv : ev2 M value = (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out).value) :
    ClaimRep M (claim0 value mu inst rlane)
      (firstClaimT (inst.map (ev2 M)) (rlane.map (ev2 M)) out) := by
  simp only [ClaimRep, claim0, wOf, List.map_drop]
  exact ⟨hv, hmu, rfl, by rw [firstClaimT]⟩
def treeG6 (κ a : ℕ) (gate : Cell) : BM TreeOutC :=
  let q1 := layEnd (headItems κ) a
  let q2 := layEnd (rep 24 (P18.layerTape κ)) q1
  treeHeadG κ a >>= fun hd ↦
  layers6G κ q1 (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) gate >>= fun cl ↦
  En.treeEndG κ q2 cl gate >>= fun en ↦
  pure ⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩
theorem treeHar : TreeHarStmt treeG6 := by
  refine fun κ hκ a gate ↦ (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [treeItems_split κ, layItems_append, layItems_append, treeProg_head]
  unfold treeG6
  refine hsA_bind (hsA_of_hs (treeHead_runs (c := c) (M := M) κ a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R := fun v ↦ HeadRep M hd v ∧ v = headVals M κ a) fun v hv ↦ ?_)
    fun o h ↦ runs_bind (runs_and hhd (runs_treeHead M κ a)) h
  obtain ⟨⟨hδ, hρ, hdd, hu, ho, hrl, hlan, hmu, hval⟩, hvv⟩ := hv
  have hρl : v.2.1.length = κ - 1 := by rw [hvv]; simp [headVals, draws]; omega
  have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
    (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
    (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
  rw [List.map_cons, hu, hρ, hrl] at hrep0
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = κ - 4 := by
    have h1 := congrArg List.length hρ
    simp only [List.length_map] at h1
    simp only [claim0, List.length_drop, List.length_cons]
    omega
  unfold treeRest
  refine hsA_bind (layers6G_runs κ hκ _ _ gate hg hpt0 _ hrep0) fun cl hcl ↦ ?_
  refine hsA_bind (hsA_forall (R := fun cl' ↦ ClaimRep M cl cl' ∧ cl.point.length = κ - 4 ∧ LtS cl.w)
    fun cl' h ↦ En.treeEnd_har κ hκ _ cl gate c M hg h.2.1 h.2.2 cl' h.1) fun en hen ↦ hsA_pure ?_
  refine runs_bind hcl fun cl' hcl' ↦
    runs_bind' (List.append_nil _).symm (hen cl' hcl') fun e he ↦ runs_pure ?_
  exact ⟨hδ, hρ, hdd, hu, he.2.1, he.2.2⟩
def claim0Multi (value : C2) (mu inst sl : List C2) : ClaimC :=
  ⟨value, mu, inst ++ sl.take 3, .first (sl.drop 3)⟩
def spG6Multi (h a : ℕ) (gate : Cell) : BM SpOutC :=
  let q1 := layEnd (spHeadItemsMulti h) a
  let q2 := layEnd (rep 3 (Lvm6.KB.layerItemsB h)) q1
  spHeadGMulti h a >>= fun hd ↦
  layers6MultiG h q1 (claim0Multi hd.value hd.mu hd.r hd.sl) gate >>= fun cl ↦
  spMidGMulti q2 hd.cst (hd.sl.take 3) hd.lanes gate >>= fun om ↦
  En.spEndMultiG h (layEnd midItemsMulti q2) cl gate >>= fun en ↦
  pure ⟨hd.r, hd.v, om.1, om.2, en.2.1, en.2.2⟩
end Lvm6.QK
end ScopeLvm6QKTree
section ScopeLvm6QCFinE
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
variable {c : Ctx} {M : Mem}
theorem highF_nil (κ ℓ : ℕ) : Whir.highF κ ℓ [] = 0 := by
  simp [Whir.highF]
theorem fvE_eq_valsE (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} (rs : List (Whir.Rnd E2)) :
    Whir.fvE z h ℓ hh (t := t) rs = Whir.valsE z h ℓ κ hh rs [] := by
  funext ps rows k
  simp [Whir.fvE, Whir.valsE, highF_nil]
def fvGen (h ℓ κ : ℕ) (rc : List RndC) (ps : List Cell) (rows : List (List (Option ℕ)))
    (gate : Cell) : BM (List C2) :=
  valsGen false h ℓ κ rc [] ps rows gate
theorem fvGen_ok (h ℓ κ : ℕ) (hh : h ≤ 64) {t : ℕ} : ∀ (c : Ctx) (M : Mem) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
      ValsAt (t := t) c M (fun _ ↦ Whir.fvE false h ℓ hh rs) (fun _ ↦ fvGen h ℓ κ rc) := by
  intro c M rc rs hr hi ps rows gate hg
  refine hsA_mono (valsEHar false h ℓ κ hh t c M rc rs hr [] ps rows gate hg) fun cs hcs p hp ↦ ?_
  rw [hcs p hp, fvE_eq_valsE false h ℓ κ hh rs]
  rfl
noncomputable def fpV (κ ℓ : ℕ) (s : List E2) (a : K) : E2 :=
  ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum +
    algebraMap K E2 (normVanishingAt κ a) *
      ((List.range ℓ).map fun j ↦ s.getD (2 ^ κ + j) 0 * algebraMap K E2 (novelAt j a)).sum
theorem eval_novelF (j : ℕ) (a : K) :
    (Whir.novelF (F := E2) j).eval (algebraMap K E2 a) = algebraMap K E2 (novelAt j a) := by
  show ((novel j).map (algebraMap K E2)).eval _ = _
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, eval_novel]
theorem eval_fpolyE (κ ℓ : ℕ) (s : List E2) (a : K) :
    (Whir.fpolyE κ ℓ s Whir.lane0).eval (algebraMap K E2 a) = fpV κ ℓ s a := by
  have hm : (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0)).eval (algebraMap K E2 a) =
      ((List.range (2 ^ κ)).map fun j ↦ s.getD j 0 * algebraMap K E2 (novelAt j a)).sum := by
    simp only [Whir.msgPolyF, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul]
    rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range, ← (bitsEquiv κ).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsEquiv_val, eval_novelF]
  have hd : ∀ j, (s.drop (2 ^ κ)).getD j 0 = s.getD (2 ^ κ + j) 0 := fun j ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  show (Whir.msgPolyF κ (fun u ↦ s.getD (bitsToNat u) 0) + Whir.highF κ ℓ (s.drop (2 ^ κ))).eval
    (algebraMap K E2 a) = _
  rw [Polynomial.eval_add, eval_highF, hm, fpV]
  simp only [hd]
end Lvm6.QC
end ScopeLvm6QCFinE
section ScopeLvm6NodeQ
set_option autoImplicit false
namespace Lvm6.Node
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.Q (eLane6)
open Lvm6.QK
open Lvm6.QD
open Lvm6.Ty (TInst6 typedProgE typedClaimsE phiVarsE PhiQE)
open Lvm6.K (treeProg)
open Lvm6.KB (spCaller6Multi spItemsB)
def pendL (L : List V.Lev) : List V.Item → ℕ → ℕ
  | [], n => n
  | .E k :: r, n => pendL L r (n + 2 * k)
  | .K k :: r, n => pendL L r (n + k)
  | .cap i :: r, n => pendL L r (n + 4 * 2 ^ (L.getD i default).lv)
  | _ :: r, _ => pendL L r 0
def partLane (pre : List V.Item) : ℕ :=
  eLane6 P6 (2 + V.queriesOf P17.levs pre) + 5 + pendL P17.levs pre 0
def aTree : ℕ := partLane P17.commitPart
def aSp : ℕ := partLane (P17.commitPart ++ P17.treePart)
def aLink : ℕ := layEnd (spItemsB 12) aSp
def aTy : ℕ := partLane (P17.commitPart ++ P17.treePart ++ P17.spongePart)
structure NodeOutE where
  tree : TreeOutC
  sp : SpOutC
  link : LinkOutC
  ty : TyOutC
def node6E (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (gate : Cell) : BM NodeOutE :=
  treeG6 18 aTree gate >>= fun t ↦ spG6Multi 12 aSp gate >>= fun s ↦
    ksLinkG6 12 10 2954 3471 3936 aLink gate >>= fun l ↦
      ty6 Ti pubC ain yIn own ownY aTy gate >>= fun y ↦ pure ⟨t, s, l, y⟩
variable {c : Ctx} {M : Mem}
end Lvm6.Node
end ScopeLvm6NodeQ
section ScopeTerminalPolynomial
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
variable {c : Ctx} {M : Mem}
theorem hs_novG_bounded {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < 2 ^ n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      have hbit := Nat.ge_two_pow_of_testBit hb
      have hi' : i < n := by
        by_contra! hni
        have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hni
        exact (not_lt_of_ge (hp.trans hbit)) hs
      exact hn i hi'
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]
end Lvm6.QC
end ScopeTerminalPolynomial
end
section
section BroadPackedBundle0231Part1
section ScopeLvm6VPhiGK
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
@[specialize] def goSum (f : ℕ → FE2) (a b : ℕ) (acc : FE2) : FE2 :=
  if a < b then goSum f (a + 1) b (acc + f a) else acc
termination_by b - a
theorem goSum_eq (f : ℕ → FE2) (b : ℕ) : ∀ (d a : ℕ) (acc : FE2), b - a = d →
    goSum f a b acc = acc + ((List.range' a (b - a)).map f).sum
  | 0, a, acc, hd => by
    rw [goSum, if_neg (by omega), hd]; simp
  | d + 1, a, acc, hd => by
    rw [goSum, if_pos (by omega), goSum_eq f b d (a + 1) _ (by omega),
      show b - a = (b - (a + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons, add_assoc]
@[inline] def cmulK (c v : FE2) : FE2 :=
  if c.im.val = 0 then (if c.re.val = 1 then v else KT.mK v c.re)
  else if c.re.val = 0 ∧ c.im.val = 1 then KT.mX v else mulE c v
theorem cmulK_eq (c v : FE2) : cmulK c v = c * v := by
  obtain ⟨⟨r⟩, ⟨i⟩⟩ := c
  unfold cmulK
  dsimp only
  split
  · rename_i hi
    subst hi
    split
    · rename_i hr
      subst hr
      exact (one_mul v).symm
    · rw [KT.mK_eq, mul_comm]
      rfl
  · split
    · rename_i hx
      obtain ⟨rfl, rfl⟩ := hx
      exact KT.mX_eq v
    · exact mulE_eq _ _
@[inline] def rd64 (a : ByteArray) (o : ℕ) : UInt64 :=
  if h : o + 8 ≤ a.size then
    a[o].toUInt64 ||| (a[o + 1].toUInt64 <<< 8) ||| (a[o + 2].toUInt64 <<< 16) ||| (a[o + 3].toUInt64 <<< 24) |||
      (a[o + 4].toUInt64 <<< 32) ||| (a[o + 5].toUInt64 <<< 40) ||| (a[o + 6].toUInt64 <<< 48) |||
      (a[o + 7].toUInt64 <<< 56)
  else 0
@[inline] def rdE (a : ByteArray) (k : ℕ) : FE2 := ⟨⟨rd64 a (16 * k)⟩, ⟨rd64 a (16 * k + 8)⟩⟩
structure GK where
  l : ℕ
  rows : Array (ℕ × ℕ × ℕ × ℕ)
  gh : Array ℕ
  go : Array ℕ
  cw : Array ℕ
  co : Array ℕ
  lj : Array ℕ
  lk : Array ℕ
  cv : ByteArray
  deriving Inhabited
def GK.coef (g : GK) (t : ℕ) : FE2 := if g.lk.getD t 0 = 0 then 1 else rdE g.cv (g.lk.getD t 0 - 1)
@[inline] def GK.cmul (g : GK) (t : ℕ) (v : FE2) : FE2 :=
  let k := g.lk.getD t 0
  if k = 0 then v else cmulK (rdE g.cv (k - 1)) v
theorem GK.cmul_eq (g : GK) (t : ℕ) (v : FE2) : g.cmul t v = g.coef t * v := by
  unfold GK.cmul GK.coef
  by_cases h : g.lk.getD t 0 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, cmulK_eq]
def rg (a : Array ℕ) (i : ℕ) : List ℕ := List.range' (a.getD i 0) (a.getD (i + 1) 0 - a.getD i 0)
def GK.ents (g : GK) : List Q4 :=
  g.rows.toList.flatMap fun r => (List.range' r.2.2.1 (r.2.2.2 - r.2.2.1)).flatMap fun h =>
    (rg g.go h).flatMap fun c => (rg g.co c).map fun t =>
      (g.coef t, r.2.1, r.1 + g.lj.getD t 0, g.cw.getD c 0 + 2 ^ 11 * g.gh.getD h 0)
def GK.okB (g : GK) : Bool :=
  decide (g.l ≤ 20) &&
  let limit := 2 ^ g.l
  g.rows.toList.all fun r => r.1 % limit == 0 &&
    (List.range' r.2.2.1 (r.2.2.2 - r.2.2.1)).all fun h => (rg g.go h).all fun c =>
      decide (g.cw.getD c 0 < 2 ^ 11) && (rg g.co c).all fun t => decide (g.lj.getD t 0 < limit)
@[specialize] def GK.valW (g : GK) (fa xlo xhi ylo yhi : ℕ → FE2) : FE2 :=
  g.rows.foldl (fun s r => s + mulE (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
    (goSum (fun h => mulE (yhi (g.gh.getD h 0))
      (goSum (fun c => mulE (ylo (g.cw.getD c 0))
        (goSum (fun t => g.cmul t (xlo (g.lj.getD t 0))) (g.co.getD c 0) (g.co.getD (c + 1) 0) 0))
        (g.go.getD h 0) (g.go.getD (h + 1) 0) 0))
      r.2.2.1 r.2.2.2 0)) 0
theorem GK.valW_eq (g : GK) (hok : g.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) (xlo xhi ylo yhi : ℕ → FE2) (hlo : ∀ j, xlo j = eqAtF (m.take g.l) j)
    (hhi : ∀ v, xhi v = eqAtF (m.drop g.l) v) (hylo : ∀ w, w < 2 ^ 11 → ylo w = eqAtF (b.take 11) w)
    (hyhi : ∀ v, yhi v = eqAtF (b.drop 11) v) :
    g.valW fa xlo xhi ylo yhi = (g.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [GK.okB, rg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨hl, hrows⟩ := hok
  unfold GK.valW GK.ents rg
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  obtain ⟨hx, hhs⟩ := hrows r hr
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, mulE_eq, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, sum_map_flatMap, mulE_eq, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  obtain ⟨hw, hcs⟩ := hhs h hh c hc
  rw [goSum_eq _ _ _ _ _ rfl, zero_add, mulE_eq, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hj := hcs t ht
  have h1 : (r.1 + g.lj.getD t 0) % 2 ^ g.l = g.lj.getD t 0 := by
    rw [Nat.add_mod, hx, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have h2 : (r.1 + g.lj.getD t 0) / 2 ^ g.l = r.1 / 2 ^ g.l := by
    obtain ⟨q, hq⟩ : 2 ^ g.l ∣ r.1 := Nat.dvd_of_mod_eq_zero hx
    rw [hq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hj, add_zero, Nat.mul_div_cancel_left _ (by positivity)]
  have hx' : eqAtF m (r.1 + g.lj.getD t 0) =
      eqAtF (m.take g.l) (g.lj.getD t 0) * eqAtF (m.drop g.l) (r.1 / 2 ^ g.l) := by
    rw [← eq_ysplit m g.l (r.1 + g.lj.getD t 0) (by omega), h1, h2]
  have hy' := eq_split b 11 (g.cw.getD c 0) (g.gh.getD h 0) (by omega) hw
  simp only [Function.comp_apply, GK.cmul_eq, qv, hlo, hhi, hylo _ hw, hyhi, hx', hy']
  ring
end Lvm6.V
end ScopeLvm6VPhiGK
section ScopeLvm6QCFinV
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)
variable {c : Ctx} {M : Mem}
def WsRep (M : Mem) (ps : List Cell) (wss : List (List C2)) (n : ℕ) : Prop :=
  wss.map (·.map (ev2 M)) =
    ps.map fun x ↦ (List.range n).map fun i ↦ algebraMap K E2 (normVanishingAt i (kv M x))
def ValsWAt {n t : ℕ} (c : Ctx) (M : Mem)
    (vals : List E2 → (Fin t → Fin n) → List (List K) → Fin t → E2) (nw : ℕ)
    (G : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2 × List (List C2))) :
    Prop :=
  ∀ (hi : List C2) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell), gate.val M = 1 →
    HsA c M (G hi ps rows gate) fun r ↦ (∀ p : Fin t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        r.1.map (ev2 M) = List.ofFn (vals (hi.map (ev2 M)) p (rowsOf M rows))) ∧ WsRep M ps r.2 nw
theorem hs_mapB2 {α β γ : Type} (f : α → BM β) (F : α → γ) (g : β → γ)
    (hf : ∀ a, Hs c M (f a) fun r ↦ g r = F a) :
    ∀ l : List α, Hs c M (mapB f l) fun rs ↦ rs.map g = l.map F
  | [] => hs_pure rfl
  | a :: l => hs_bind (hf a) fun r hr ↦ hs_bind (hs_mapB2 f F g hf l) fun rs hrs ↦
    hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])
theorem map_range_getD {α β : Type} (G : α → β) (l : List α) (d : α) :
    (List.range l.length).map (fun k ↦ G (l.getD k d)) = l.map G := by
  apply List.ext_getElem
  · simp
  intro k h1 _
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]
theorem colL_eqW (κ n x : ℕ) (hκ : κ ≤ n) (wl : List E2)
    (hw : wl = (List.range n).map fun i ↦ algebraMap K E2 (normVanishingAt i (K.ofBits x)))
    (y : List E2) :
    Whir.colL κ x y = Whir.prodL (fun i X ↦ 1 + (X * wl.getD i 0 + X)) κ y := by
  refine prodL_congr κ _ _ y fun i hi X ↦ ?_
  rw [hw, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  linear_combination (-X) * two_E2
def colsGW (z one lam : C2) (y : List C2) (ν : ℕ) : List (List C2) → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | ws :: wss, pw, acc => g2Mul pw lam z >>= fun pw' ↦
      prodFG z one (colFac z one ws) ν y >>= fun cv ↦ g2Mul pw' cv acc >>= fun acc' ↦
        colsGW z one lam y ν wss pw' acc'
theorem hsA_colsGW {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (lam : C2)
    (y : List C2) {ν nw : ℕ} (hν : ν ≤ nw) : ∀ (xs : List Cell) (wss : List (List C2)) (m : ℕ)
      (pw acc : C2), WsRep M xs wss nw → ev2 M pw = ev2 M lam ^ (m + 1) →
      HsA c M (colsGW z one lam y ν wss pw acc) fun r ↦ ev2 M r = ev2 M acc +
        colsV (ev2 M lam) (fun x ↦ Whir.colL ν x (y.map (ev2 M))) (xs.map fun x ↦ kToNat (kv M x)) m
  | [], [], _, _, _, _, _ => hsA_pure (by simp [colsV])
  | [], _ :: _, _, _, _, h, _ => absurd h (by simp [WsRep])
  | _ :: _, [], _, _, _, h, _ => absurd h (by simp [WsRep])
  | x :: xs, ws :: wss, m, pw, acc, hw, hpw => by
    simp only [WsRep, List.map_cons, List.cons.injEq] at hw
    have hp1 : ev2 M (pw) * ev2 M lam = ev2 M lam ^ (m + 2) := by rw [hpw]; ring
    refine hsA_bind (hsA_of_hs (hs_g2Mul pw lam z)) fun pw' hpw' ↦
      hsA_bind (hsA_prodFG hz hone ν (colFac z one ws)
        (fun i X ↦ 1 + (X * (ws.map (ev2 M)).getD i 0 + X))
        (fun i x' ↦ hsA_of_hs (hs_colFac hz hone ws i x')) y) fun cv hcv ↦
      hsA_bind (hsA_of_hs (hs_g2Mul pw' cv acc)) fun acc' hacc' ↦
      hsA_mono (hsA_colsGW hz hone lam y hν xs wss (m + 1) pw' acc' hw.2 (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1, hcv,
      ← colL_eqW ν nw _ hν _ (by rw [hw.1, ofBits_kToNat])]
    simp only [List.map_cons, colsV]
    ring
noncomputable def psV (lam : E2) : List E2 → ℕ → E2
  | [], _ => 0
  | v :: vs, m => lam ^ (m + 2) * v + psV lam vs (m + 1)
theorem psV_ofFn (lam : E2) : ∀ (t : ℕ) (f : Fin t → E2) (m : ℕ),
    psV lam (List.ofFn f) m = ∑ k : Fin t, lam ^ (m + (k : ℕ) + 2) * f k
  | 0, _, _ => by simp [psV]
  | t + 1, f, m => by
    rw [List.ofFn_succ, psV, psV_ofFn lam t, Fin.sum_univ_succ]
    have e : ∀ k : Fin t, m + 1 + (k : ℕ) + 2 = m + ((k.succ : Fin (t + 1)) : ℕ) + 2 :=
      fun k ↦ by simp only [Fin.val_succ]; omega
    simp only [e, Fin.val_zero, Nat.add_zero]
def psumG (z lam : C2) : List C2 → C2 → C2 → BM C2
  | [], _, acc => pure acc
  | v :: vs, pw, acc => g2Mul pw lam z >>= fun pw' ↦ g2Mul pw' v acc >>= fun acc' ↦
      psumG z lam vs pw' acc'
theorem hs_psumG {z : C2} (hz : z.val M = 0) (lam : C2) : ∀ (vs : List C2) (m : ℕ) (pw acc : C2),
    ev2 M pw = ev2 M lam ^ (m + 1) →
    Hs c M (psumG z lam vs pw acc) fun r ↦ ev2 M r = ev2 M acc + psV (ev2 M lam) (vs.map (ev2 M)) m
  | [], _, _, _, _ => hs_pure (by simp [psV])
  | v :: vs, m, pw, acc, hpw => by
    have hp1 : ev2 M pw * ev2 M lam = ev2 M lam ^ (m + 2) := by rw [hpw]; ring
    refine hs_bind (hs_g2Mul pw lam z) fun pw' hpw' ↦ hs_bind (hs_g2Mul pw' v acc) fun acc' hacc' ↦
      hs_mono (hs_psumG hz lam vs (m + 1) pw' acc' (by
        rw [ev2_mul hpw', ev2_of_zero hz, add_zero, hp1])) fun r hr ↦ ?_
    rw [hr, ev2_mul hacc', ev2_mul hpw', ev2_of_zero hz, add_zero, hp1]
    simp only [List.map_cons, psV]
    ring
end Lvm6.QC
end ScopeLvm6QCFinV
end BroadPackedBundle0231Part1
section BroadPackedBundle0232Part1
section ScopeLvm6VPhiBK
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def gpw (g : FE2) : ℕ → FE2
  | 0 => 1
  | z + 1 => gpw g z * g
theorem gpw_sq (g : FE2) : ∀ u, gpw g (2 * u) = gpw (g * g) u
  | 0 => rfl
  | u + 1 => by
    rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring, gpw, gpw, gpw, gpw_sq g u, mul_assoc]
structure BKB where
  xb : ℕ
  a : ℕ
  yb : ℕ
  bb : ℕ
  n : ℕ
  L : ℕ
  β : ℕ
  nb : ℕ
  bo : List ℕ
  iw : ℕ
  ow : ℕ
  g : FE2
  deriving Inhabited
def BKB.tpl (k : BKB) : List Q4 :=
  (k.bo.flatMap fun o => (List.range k.nb).map fun z => ((1 : FE2), o, z, z)) ++
    (List.range k.nb).map fun z => (gpw k.g z, k.ow, k.iw, z)
def sglCov (t : List Q4) : RCov := ⟨⟨#[], #[], #[], #[], (t.map fun e => (⟨e.2.1, e.2.2.1, e.1, e.2.2.2⟩ : CSgl)).toArray⟩, #[]⟩
theorem sglCov_ents (t : List Q4) : (sglCov t).ents = t := by
  have h0 : ∀ (β : ℕ) (sl ce : Array ℕ), (default : FBk).ents β sl ce = [] := fun _ _ _ => rfl
  simp [sglCov, RCov.ents, FCov.ents, h0, Function.comp_def]
def BKB.toCTpl (k : BKB) : CTpl := ⟨k.xb, k.a, k.yb, k.bb, k.n, k.L, sglCov k.tpl, sglCov [], sglCov []⟩
def BKB.ents (k : BKB) : List Q4 := k.toCTpl.ents
def BKB.okB (k : BKB) : Bool :=
  k.toCTpl.okB && decide (k.β ≤ k.a) && decide (k.β ≤ k.bb) && decide (k.nb ≤ 2 ^ k.β)
def powPre : FE2 → List FE2 → ℕ → FE2 × FE2
  | g, r :: rs, e =>
    let q := powPre (mulE g g) rs (e / 2)
    let h0 := 1 + r
    let h1 := mulE g r
    (mulE (h0 + h1) q.1 + (if e % 2 = 1 then mulE h0 q.2 else 0), mulE (if e % 2 = 1 then h1 else h0) q.2)
  | g, [], e => (if e = 0 then 0 else 1, if e = 0 then 1 else g)
theorem gpw_eqAt (g r0 : FE2) (rs : List FE2) (x : ℕ) : gpw g x * eqAtF (r0 :: rs) x =
    (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2)) := by
  rw [eqAtF_succ]
  obtain ⟨q, rfl | rfl⟩ : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := ⟨x / 2, by omega⟩
  · rw [if_neg (by omega), if_neg (by omega), show 2 * q / 2 = q by omega, gpw_sq]
    ring
  · rw [if_pos (by omega), if_pos (by omega), show (2 * q + 1) / 2 = q by omega, gpw, gpw_sq]
    ring
theorem powPre_eq : ∀ (r : List FE2) (g : FE2) (e : ℕ), e ≤ 2 ^ r.length →
    powPre g r e = (((List.range e).map fun z => gpw g z * eqAtF r z).sum, gpw g e * eqAtF r e)
  | [], g, e, he => by
    have : e = 0 ∨ e = 1 := by simp at he; omega
    rcases this with rfl | rfl <;> simp [powPre, gpw]
  | r0 :: rs, g, e, he => by
    have hq : e / 2 ≤ 2 ^ rs.length := by simp only [List.length_cons, pow_succ] at he; omega
    rw [powPre, powPre_eq rs (mulE g g) (e / 2) hq]
    simp only [mulE_eq]
    rw [show (fun z => gpw g z * eqAtF (r0 :: rs) z) =
      (fun x => (if x % 2 = 1 then g * r0 else 1 + r0) * (gpw (g * g) (x / 2) * eqAtF rs (x / 2))) from
        funext (gpw_eqAt g r0 rs), gpw_eqAt g r0 rs e]
    have hS := fun q => sum_range_pairG (fun u => gpw (g * g) u * eqAtF rs u) (1 + r0) (r0 * g) q
    obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
    · have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [h]
      simp only [e1, e2, show (0 : ℕ) ≠ 1 from by decide, if_false, add_zero]
    · have e3 : (2 * q + 1) % 2 = 1 := by omega
      have e4 : (2 * q + 1) / 2 = q := by omega
      have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      have h := hS q
      simp only [mul_comm r0 g] at h
      rw [range_add1 (2 * q), List.map_append, List.sum_append, h]
      simp only [e1, e2, e3, e4, if_true, show (0 : ℕ) ≠ 1 from by decide, if_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
def BKB.V0 (k : BKB) (fa : ℕ → FE2) (p r : List FE2) : FE2 :=
  let zr := eqAtF (r.drop k.β) 0
  let B := mulE (mulE (eqAtF (p.drop k.β) 0) zr) (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1
  let W := mulE zr (powPre k.g (r.take k.β) k.nb).1
  mulE (k.bo.foldl (fun s o => s + fa o) 0) B + mulE (mulE (fa k.ow) (eqAtF p k.iw)) W
theorem BKB.V0_eq (k : BKB) (fa : ℕ → FE2) (p r : List FE2) (hp : k.β ≤ p.length) (hr : k.β ≤ r.length)
    (hnb : k.nb ≤ 2 ^ k.β) :
    k.V0 fa p r = (k.tpl.map (qv fa (eqAtF p) (eqAtF r))).sum := by
  have hpt : (p.take k.β).length = k.β := by simp; omega
  have hrt : (r.take k.β).length = k.β := by simp; omega
  have hsp : ∀ z, z < 2 ^ k.β → eqAtF p z = eqAtF (p.take k.β) z * eqAtF (p.drop k.β) 0 := fun z hz => by
    rw [← eq_split p k.β z 0 hp hz, mul_zero, add_zero]
  have hsr : ∀ z, z < 2 ^ k.β → eqAtF r z = eqAtF (r.take k.β) z * eqAtF (r.drop k.β) 0 := fun z hz => by
    rw [← eq_split r k.β z 0 hr hz, mul_zero, add_zero]
  have hB : (wPreH (hzip (p.take k.β) (r.take k.β)) k.nb).1 =
      ((List.range k.nb).map fun z => eqAtF (p.take k.β) z * eqAtF (r.take k.β) z).sum := by
    rw [wPreH_eq, wPre_eq _ _ _ (by rw [hpt, hrt]) (by rw [hpt]; exact hnb)]
  have hW : (powPre k.g (r.take k.β) k.nb).1 =
      ((List.range k.nb).map fun z => gpw k.g z * eqAtF (r.take k.β) z).sum := by
    rw [powPre_eq _ _ _ (by rw [hrt]; exact hnb)]
  unfold BKB.V0 BKB.tpl
  simp only [mulE_eq]
  rw [hB, hW, foldl_add_eq, zero_add, List.map_append, List.sum_append, sum_map_flatMap, List.map_map]
  congr 1
  · rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have hz' := lt_of_lt_of_le (List.mem_range.mp hz) hnb
    simp only [Function.comp_apply, qv]
    rw [hsp z hz', hsr z hz']
    ring
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    simp only [Function.comp_apply, qv]
    rw [hsr z (lt_of_lt_of_le (List.mem_range.mp hz) hnb)]
    ring
def BKB.XH (k : BKB) (m : List FE2) : FE2 := eqAtF ((m.drop k.a).drop k.L) (k.xb / 2 ^ (k.a + k.L))
def BKB.YH (k : BKB) (b : List FE2) : FE2 := eqAtF ((b.drop k.bb).drop k.L) (k.yb / 2 ^ (k.bb + k.L))
def BKB.valW (k : BKB) (fa : ℕ → FE2) (m b : List FE2) : FE2 :=
  clsCombF k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (k.V0 fa (m.take k.a) (b.take k.bb)) 0 0
theorem BKB.valW_eq (k : BKB) (hok : k.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) : k.valW fa m b = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [BKB.okB, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hc, hβa⟩, hβb⟩, hnb⟩ := hok
  have hc2 := hc
  simp only [CTpl.okB, Bool.and_eq_true, decide_eq_true_eq] at hc2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hbb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc2
  have ha' : k.a + k.L ≤ 20 := by simpa [BKB.toCTpl] using ha
  have hbb' : k.bb + k.L ≤ 21 := by simpa [BKB.toCTpl] using hbb
  unfold BKB.valW BKB.ents
  rw [class_eq fa m b k.toCTpl (by simp only [BKB.toCTpl]; omega) (by simp only [BKB.toCTpl]; omega) hc,
    clsCombF_eq]
  simp only [BKB.toCTpl, sglCov_ents, List.map_nil, List.sum_nil]
  rw [k.V0_eq fa _ _ (by simp [hm]; omega) (by simp [hb]; omega) hnb]
  rfl
end Lvm6.V
end ScopeLvm6VPhiBK
section ScopeLvm6NodeChildOk
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V
open Lvm6.QK Lvm6.QK.W Lvm.QSig Lvm.QLink
open LeanVM.Parameters
def toEv : V.Val → Ev
  | .e x => .read x
  | .c x => .sample x
  | .cap ht w => .commit ht w fun _ ↦ []
  | .rows _ _ r => .query r
def NoRows (vs : List V.Val) : Prop := ∀ v ∈ vs, ∀ i ps r, v ≠ .rows i ps r
def afterV {α : Type} : VerifierProgram α → List V.Val → Option (VerifierProgram α)
  | p, [] => some p
  | .read k, .e x :: tr => afterV (k x) tr
  | .sample k, .c x :: tr => afterV (k x) tr
  | .commit ht w k, .cap ht' w' :: tr => if ht = ht' ∧ w = w' then afterV k tr else none
  | .query i ps k, .rows i' ps' r :: tr => if i = i' ∧ ps = ps' then afterV (k r) tr else none
  | _, _ :: _ => none
theorem replay_of_afterV : ∀ (p : VerifierProgram Bool) (vs : List V.Val),
    afterV p vs = some (.ret true) → V.replay p vs = true
  | p, [], h => by
    simp only [afterV, Option.some.injEq] at h
    subst h
    rfl
  | p, v :: vs, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact replay_of_afterV _ vs h
      | (split at h
         · rename_i hc
           obtain ⟨rfl, rfl⟩ := hc
           simp only [V.replay, beq_self_eq_true, Bool.and_self, Bool.true_and]
           exact replay_of_afterV _ vs h
         · simp at h)
theorem afterV_append {α : Type} : ∀ (p : VerifierProgram α) (l₁ l₂ : List V.Val),
    afterV p (l₁ ++ l₂) = (afterV p l₁).bind fun q ↦ afterV q l₂
  | p, [], l₂ => by simp [afterV]
  | p, v :: l₁, l₂ => by
    cases p <;> cases v <;> simp only [List.cons_append, afterV, Option.bind_none]
    all_goals first
      | exact afterV_append _ l₁ l₂
      | (split
         · exact afterV_append _ l₁ l₂
         · rfl)
theorem afterV_bind_of {α β : Type} (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α)
    (l : List V.Val) {q : VerifierProgram α}, afterV p l = some q → afterV (p.bind f) l = some (q.bind f)
  | p, [], _, h => by simp only [afterV, Option.some.injEq] at h; simp [afterV, h]
  | p, v :: vs, _, h => by
    cases p <;> cases v <;> simp only [afterV, reduceCtorEq] at h
    all_goals first
      | exact afterV_bind_of f _ vs h
      | (split at h
         · rename_i hc
           simp only [VerifierProgram.bind, afterV, hc, and_self, ↓reduceIte]
           exact afterV_bind_of f _ vs h
         · simp at h)
theorem afterV_bind_append {α β : Type} (f : α → VerifierProgram β) {p : VerifierProgram α}
    {l₁ : List V.Val} {a : α} (h : afterV p l₁ = some (.ret a)) (l₂ : List V.Val) :
    afterV (p >>= f) (l₁ ++ l₂) = afterV (f a) l₂ := by
  rw [afterV_append, show p >>= f = p.bind f from rfl, afterV_bind_of f p l₁ h]
  rfl
theorem afterV_of_after {α : Type} : ∀ (p : VerifierProgram α) (vs : List V.Val) {q : VerifierProgram α},
    NoRows vs → p.after (vs.map toEv) = some q → afterV p vs = some q
  | p, [], _, _, h => by simpa [afterV, VerifierProgram.after] using h
  | p, v :: vs, _, hn, h => by
    have hn' : NoRows vs := fun w hw ↦ hn w (List.mem_cons_of_mem _ hw)
    cases v with
    | rows i ps r => exact absurd rfl (hn _ (by simp) i ps r)
    | _ =>
      cases p <;> simp only [List.map_cons, toEv, VerifierProgram.after, reduceCtorEq] at h
      all_goals first
        | exact afterV_of_after _ vs hn' h
        | (split at h
           · rename_i hc
             simp only [afterV, hc, and_self, ↓reduceIte]
             exact afterV_of_after _ vs hn' h
           · simp at h)
theorem afterV_of_runs {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : Runs M lay p P) (hp : PowLay M lay) {vs : List V.Val} (hn : NoRows vs)
    (he : EvMatch M lay (vs.map toEv)) : ∃ out, afterV p vs = some (.ret out) ∧ P out := by
  obtain ⟨out, h1, h2⟩ := h hp _ he
  exact ⟨out, afterV_of_after p vs hn h1, h2⟩
variable {M : Mem}
def PowLanes6 (P : List PE6) (ws : List Word) : Prop :=
  ∀ i < P.length, ∀ st g, (P.getD i default).k = .fs st g → lw ws (ansLane6 P i + 2) < 2 ^ (64 - g)
end Lvm6.Node
end ScopeLvm6NodeChildOk
section ScopeLvm6QCFinB
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
variable {c : Ctx} {M : Mem}
def ClaimAt (Pre : Mem → Prop) (cl : Ring.Claim) (G : List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (x : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G x gate) fun o ↦ ev2 M o = cl.1 (x.map (ev2 M))
def eqPtG (z one : C2) : List C2 → List C2 → BM C2
  | ai :: a, xi :: x => g2Add ai xi >>= fun s ↦ g2Add one s >>= fun f ↦ eqPtG z one a x >>= fun p ↦
      g2Mul f p z
  | _, _ => pure one
theorem hs_eqPtG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) : ∀ a x : List C2,
    Hs c M (eqPtG z one a x) fun r ↦ ev2 M r = eqPt (a.map (ev2 M)) (x.map (ev2 M))
  | [], _ => hs_pure (by simp [eqPt, hone])
  | _ :: _, [] => hs_pure (by simp [eqPt, hone])
  | ai :: a, xi :: x => hs_bind (hs_g2Add ai xi) fun s hs ↦ hs_bind (hs_g2Add one s) fun f hf ↦
    hs_bind (hs_eqPtG hz hone a x) fun p hp ↦ hs_mono (hs_g2Mul f p z) fun r hr ↦ by
      rw [ev2_mul hr, ev2_of_zero hz, add_zero, ev2_add hf, ev2_add hs, hone, hp]
      simp only [eqPt, List.map_cons, List.zipWith_cons_cons, List.prod_cons]
      linear_combination (-(ev2 M ai * ev2 M xi) *
        (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (a.map (ev2 M)) (x.map (ev2 M))).prod) *
          two_E2
def eqClaimG (a : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one a x
theorem eqClaim_ok (Pre : Mem → Prop) (a : List C2) (al : List E2) (v : E2)
    (ha : ∀ M, Pre M → a.map (ev2 M) = al) :
    ClaimAt Pre ((fun pt ↦ eqPt al pt), v) (eqClaimG a) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) a x) fun r hr ↦ ?_)
  rw [hr, ha M hP]
def ringClaimG (μ : ℕ) (r f g : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  ringWeightGen r (x.take μ) f g gate
theorem ringClaim_ok (Pre : Mem → Prop) (μ : ℕ) (r f g : List C2) (rv sv fv gv : List E2)
    (hr : ∀ M, Pre M → r.map (ev2 M) = rv ∧ f.map (ev2 M) = fv ∧ g.map (ev2 M) = gv) :
    ClaimAt Pre (Ring.ringClaim μ rv sv [] fv gv) (ringClaimG μ r f g) := by
  intro c M hP x gate hg
  refine hsA_mono (ringWeightHar c M r (x.take μ) f g gate hg) fun o ho ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hr M hP
  rw [ho, h1, h2, h3, List.map_take]
  simp [Ring.ringClaim, eqEvalF]
end Lvm6.QC
end ScopeLvm6QCFinB
end BroadPackedBundle0232Part1
end
