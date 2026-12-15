-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Realize
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
-- Generic Lvm6XFill run lemmas from #140.
theorem readF_run {l : List Ev} {y : E2} (h : (readF chalE2).after l = some (.ret y)) :
    ∃ x, l = [Ev.read x] ∧ y = e2OfE x := by
  rcases l with _ | ⟨e, es⟩
  · simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
    rename_i x
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    refine ⟨x, rfl, ?_⟩
    have h3 : VerifierProgram.ret (chalE2.rd x) = VerifierProgram.ret y := h2.symm
    exact (VerifierProgram.ret.inj h3).symm

theorem readFs_run : ∀ (n : ℕ) {l : List Ev} {ys : List E2}, (readFs chalE2 n).after l = some (.ret ys) →
    l.length = n ∧ ∀ k < n, ∃ x, l[k]? = some (Ev.read x) ∧ ys.getD k 0 = e2OfE x
  | 0, l, ys, h => by
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨rfl, fun k hk => absurd hk (by omega)⟩
  | n + 1, l, ys, h => by
    obtain ⟨y, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
    obtain ⟨x, rfl, rfl⟩ := readF_run h1
    obtain ⟨ys', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret h2
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : ys = e2OfE x :: ys' := VerifierProgram.ret.inj h5
    subst h6
    obtain ⟨hl, hv⟩ := readFs_run n h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨x, by simp, rfl⟩
    | succ k =>
      obtain ⟨x', h7, h8⟩ := hv k (by omega)
      exact ⟨x', by simpa using h7, by simpa using h8⟩

theorem roundP_run {g : ℕ} {l : List Ev} {r : Rnd E2} (h : (roundP chalE2 g).after l = some (.ret r)) :
    ∃ c c' : E, l[5]? = some (Ev.sample c) ∧ l[6]? = some (Ev.sample c') ∧ r.α = e2OfE c ∧ r.β = e2OfE c' := by
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, rfl, -⟩ := readF_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, rfl, -⟩ := readF_run h2
  obtain ⟨_, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, rfl, -⟩ := readF_run h3
  obtain ⟨_, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨_, rfl, -⟩ := readF_run h4
  obtain ⟨v, l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h5
  obtain ⟨rfl, h6⟩ := after_ret_eq hE
  match cs, hlen with
  | [c'], _ =>
    have h7 := (VerifierProgram.ret.inj h6).symm
    subst h7
    exact ⟨c, c', by simp, by simp, rfl, rfl⟩

theorem roundsP_run {g : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsP chalE2 g j).after l = some (.ret rs) →
    rs.length = j ∧ ∀ k < j, ∃ c c' : E, l[7 * k + 5]? = some (Ev.sample c) ∧ l[7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    have h3 : rs = [] := VerifierProgram.ret.inj h2
    exact ⟨by simp [h3], fun k hk => absurd hk (by omega)⟩
  | j + 1, l, rs, h => by
    obtain ⟨r, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret hA
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : rs = r :: rs' := VerifierProgram.ret.inj h5
    subst h6
    have hl1 : l₁.length = 7 := after_length _ (follows_roundP g) h1
    obtain ⟨hl, hv⟩ := roundsP_run j h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := roundP_run h1
      exact ⟨c, c', by rw [List.getElem?_append_left (by omega)]; exact a1,
        by rw [List.getElem?_append_left (by omega)]; exact a2, a3, a4⟩
    | succ k =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := hv k (by omega)
      refine ⟨c, c', ?_, ?_, by simpa using a3, by simpa using a4⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.append_nil]
        exact a1
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.append_nil]
        exact a2

/-- **A tail's high parts** are its first `nh` reads. -/
theorem tailP_hi {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i gO gQ : ℕ) (vals)
    {l : List Ev} {o : TailOut E2 L.ko L.t n} (h : (tailP L chalE2 ht wd i gO gQ vals).after l = some (.ret o)) :
    ∀ k < L.nh, ∃ x, l[k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  obtain ⟨hi, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨hl, hv⟩ := readFs_run L.nh h1
  have ho : o.hi = hi := by
    obtain ⟨_, _, l₃, rfl, -, hB⟩ := after_bind_ret hA
    obtain ⟨_, _, l₄, rfl, -, hC⟩ := after_bind_ret hB
    obtain ⟨_, _, l₅, rfl, -, hD⟩ := after_bind_ret hC
    obtain ⟨_, _, l₆, rfl, -, hE⟩ := after_bind_ret hD
    obtain ⟨_, _, l₇, rfl, -, hF⟩ := after_bind_ret hE
    obtain ⟨_, _, l₈, rfl, -, hG⟩ := after_bind_ret hF
    obtain ⟨-, hH⟩ := after_ret_eq hG
    rw [VerifierProgram.ret.inj hH]
  intro k hk
  obtain ⟨x, h1, h2⟩ := hv k hk
  exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [ho]; exact h2⟩

theorem length_rounds (ℓ : ℕ) : ((List.replicate ℓ roundOps).flatten).length = 7 * ℓ := by
  simp [roundOps, List.length_flatten]; ring


theorem mid_seg {n ℓ n' ℓ' : ℕ} (M : MidLv E2 WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut E2 M.L.ko M.L.t n} {l' : List Ev} (hR : RunMid M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ := (after_length _ (follows_roundsP M.g ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (follows_tailP M.L M.ht M.wd M.i M.gO M.gQ (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := roundsP_run ℓ h1
  have hT := tailP_hi M.L M.ht M.wd M.i M.gO M.gQ (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlen, fun k hk => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop]
    congr 1
    rw [a1, a3]
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hT k hk
    refine ⟨x, ?_, b2⟩
    have hnh : M.L.nh ≤ (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length := by simp [tailOps]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

theorem length_rounds4 : ((List.replicate 4 roundOps).flatten).length = 28 := by
  rw [length_rounds]


theorem fin_seg {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2} (hR : RunFin H19.finD (h.drop N) rs sc) :
    rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 36, ∃ x, h[N + 7 * 4 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 28 := (after_length _ (follows_roundsP H19.finD.g 4) h1).trans length_rounds4
  obtain ⟨hlen, hr⟩ := roundsP_run 4 h1
  have hnf : H19.finD.Fv.nf = 36 := rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 36 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 4 + k = N + (28 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
    exact b1

def ChF (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndH i, rdE2 M (F17.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (F17.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2


def HiF (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndH i, rdE2 M (F17.hi i + 2 * k) = hi.getD k 0


def SF (M : Mem) (sc : List E2) : Prop := ∀ k < 36, rdE2 M (F17.s + 2 * k) = sc.getD k 0


def FrontSeg (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc,
    RunMid H19.mid0 (h.drop firstOpenEvent24) rs0 o0 l1 → RunMid H19.mid1 l1 rs1 o1 l2 → RunMid H19.mid2 l2 rs2 o2 l3 →
    RunFin H19.finD l3 rs4 sc →
    ChF M 0 rs0 ∧ ChF M 1 rs1 ∧ ChF M 2 rs2 ∧ ChF M 3 rs4 ∧
      HiF M 0 o0.hi ∧ HiF M 1 o1.hi ∧ HiF M 2 o2.hi ∧ SF M sc

theorem mem_ch {i k : ℕ} (hi : i < 4) (hk : k < rndH i) :
    (firstOpenEvent24 + fg24.base i + 7 * k + 5, F17.ch i k) ∈ reqs24 ∧ (firstOpenEvent24 + fg24.base i + 7 * k + 6, F17.ch i k + 2) ∈ reqs24 := by
  unfold reqs24
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp [fg24]⟩⟩))))

theorem mem_hi {i k : ℕ} (hi : i < 3) (hk : k < rndH i) :
    (firstOpenEvent24 + fg24.base i + 7 * rndH i + k, F17.hi i + 2 * k) ∈ reqs24 := by
  unfold reqs24
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

theorem mem_s {k : ℕ} (hk : k < 36) : (firstOpenEvent24 + fg24.base 3 + 7 * 4 + k, F17.s + 2 * k) ∈ reqs24 := by
  unfold reqs24
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqs24 → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqs24 → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x)
include hS

theorem chF_of {i : ℕ} (hi : i < 4) {rs : List (Rnd E2)} (hl : rs.length = rndH i)
    (hr : ∀ k < rndH i, ∃ c c' : E, h[firstOpenEvent24 + fg24.base i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[firstOpenEvent24 + fg24.base i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChF M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := mem_ch hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
theorem hiF_of {i : ℕ} (hi : i < 3) {hs : List E2}
    (hh : ∀ k < rndH i, ∃ x, h[firstOpenEvent24 + fg24.base i + 7 * rndH i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiF M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (mem_hi hi hk) x b1, b2]

include hR in

theorem mid_level {n ℓ n' ℓ' : ℕ} (Md : MidLv E2 WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 3) (hℓ : ℓ = rndH i)
    (hnh : Md.L.nh = rndH i) (hT : (tailOps Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i).length = fg24.tl i)
    {rs : List (Rnd E2)} {o : TailOut E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : RunMid Md (h.drop (firstOpenEvent24 + fg24.base i)) rs o l') :
    l' = h.drop (firstOpenEvent24 + fg24.base (i + 1)) ∧ ChF M i rs ∧ HiF M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := mid_seg Md hRun
  subst hℓ
  refine ⟨?_, chF_of hS (by omega) e2 e3, hiF_of hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show fg24.base (i + 1) = fg24.base i + 7 * rndH i + fg24.tl i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

include hR in
theorem fin_level {rs : List (Rnd E2)} {sc : List E2} (hRun : RunFin H19.finD (h.drop (firstOpenEvent24 + fg24.base 3)) rs sc) :
    ChF M 3 rs ∧ SF M sc := by
  obtain ⟨e1, e2, e3⟩ := fin_seg hRun
  refine ⟨chF_of hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (mem_s hk) x b1, b2]

include hR in

theorem frontSeg_of : FrontSeg M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs4 sc r0 r1 r2 r4
  have r0' : RunMid H19.mid0 (h.drop (firstOpenEvent24 + fg24.base 0)) rs0 o0 l1 := by simpa only [FillGeo.base, Nat.add_zero] using r0
  have n0 : H19.mid0.L.nh = rndH 0 := rfl
  have n1 : H19.mid1.L.nh = rndH 1 := rfl
  have n2 : H19.mid2.L.nh = rndH 2 := rfl

  have t0 : (tailOps H19.mid0.L.nh H19.mid0.ht H19.mid0.wd H19.mid0.L.ko H19.mid0.L.kq H19.mid0.i).length = fg24.tl 0 := rfl
  have t1 : (tailOps H19.mid1.L.nh H19.mid1.ht H19.mid1.wd H19.mid1.L.ko H19.mid1.L.kq H19.mid1.i).length = fg24.tl 1 := rfl
  have t2 : (tailOps H19.mid2.L.nh H19.mid2.ht H19.mid2.wd H19.mid2.L.ko H19.mid2.L.kq H19.mid2.i).length = fg24.tl 2 := rfl

  obtain ⟨q1, c0, h0⟩ := mid_level hS hR H19.mid0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := mid_level hS hR H19.mid1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨q3, c2, h2⟩ := mid_level hS hR H19.mid2 (i := 2) (by norm_num) rfl n2 t2 r2
  rw [show (2 + 1 : ℕ) = 3 from rfl] at q3
  rw [q3] at r4



  obtain ⟨c4, s4⟩ := fin_level hS hR r4
  exact ⟨c0, c1, c2, c4, h0, h1, h2, s4⟩

end Levels



#print axioms mid_seg
#print axioms fin_seg
#print axioms frontSeg_of
end Lvm6.X.Wide
