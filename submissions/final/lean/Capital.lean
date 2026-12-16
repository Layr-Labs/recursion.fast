import Fiber

/-!
A single potential for biased collisions at several Merkle depths.
The adversary may choose the width and the target set from the entire
preceding log. The next answer is uniform on 256 bits. Each earlier log
entry can expose at most one target value at the particular queried node.

Charge a hit of width b by multiplying the capital by 1 + 2^b/2^189.
Its mean relative gain at step s is at most 8s/N² for N = 2^96.
Multiplying the excess capital by (2-s/N)^8 cancels that growth up to
an additive drift. This form is zero initially and works at every prefix.
-/
namespace Weighted
noncomputable section
open HashBits Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def N : ℝ := 2^96
def limit : ℝ := 2^45-1
def gain (b : ℕ) : ℝ := 1 + 2^b / 2^189
def raw (x w : ℝ) : ℝ := (2-x)^8*(w-1)
def potential (s : ℕ) (w : ℝ) := raw (s/N) w / limit

lemma Npos : 0 < N := by unfold N; positivity
lemma limitPos : 0 < limit := by norm_num [limit]
lemma gainOne (b : ℕ) : 1 ≤ gain b := le_add_of_nonneg_right (by positivity)
lemma potZero (s : ℕ) : potential s 1 = 0 := by simp [potential,raw]
lemma potNonneg {w : ℝ} (hw : 1 ≤ w) (s : ℕ) : 0 ≤ potential s w :=
  div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hw)) limitPos.le

lemma endpoint {w : ℝ} {s : ℕ} (hs : (s:ℝ) ≤ N) (hw : 2^45 ≤ w) :
    1 ≤ potential s w := by
  have h : 1 ≤ (2 - (s:ℝ)/N)^8 := one_le_pow₀ (by linarith [div_le_one_of_le₀ hs Npos.le])
  rw [potential,raw,le_div_iff₀ limitPos,one_mul]
  exact (show limit ≤ w - 1 from sub_le_sub_right hw 1).trans
    (le_mul_of_one_le_left (limitPos.le.trans (sub_le_sub_right hw 1)) h)

lemma cost_step {x y w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1)
    (hw : 1 ≤ w) :
    raw (x+y) (w*(1+8*x*y)) ≤ raw x w + 1024*y := by
  let a := 2-(x+y)
  have ha : 0 ≤ a := by unfold a; linarith
  have ha2 : a ≤ 2 := by unfold a; linarith
  have hax : a*x ≤ 1 := by unfold a; nlinarith [sq_nonneg (x-1),mul_nonneg hx hy]
  have hbin : a^8 + 8*a^7*y ≤ (a+y)^8 := by
    rw [← sub_nonneg]
    ring_nf
    positivity
  have ha7 : a^7 ≤ 128 := (pow_le_pow_left₀ ha ha2 7).trans (by norm_num)
  have hwy : 0 ≤ 8*a^7*y*w := by have := zero_le_one.trans hw; positivity
  calc
    raw (x+y) (w*(1+8*x*y)) =
        a^8*(w-1) + 8*a^7*y*w*(a*x) := by unfold raw a; ring
    _ ≤ a^8*(w-1) + 8*a^7*y*w :=
      add_le_add_right (mul_le_of_le_one_right hwy hax) _
    _ = (a^8+8*a^7*y)*(w-1) + 8*a^7*y := by ring
    _ ≤ (a+y)^8*(w-1) + 1024*y :=
      add_le_add (mul_le_mul_of_nonneg_right hbin (sub_nonneg.mpr hw))
        (mul_le_mul_of_nonneg_right (by linarith) hy)
    _ = raw x w + 1024*y := by rw [show a+y = 2-x by unfold a; ring,raw]

-- Even if the prior exposure set is adversarial, each target has few preimages.
def hits (b : ℕ) (t : Finset ℕ) := univ.filter (fun a : Word => keep b a ∈ t)

lemma hit_card {s b : ℕ} (hb : b ≤ 256) (t : Finset ℕ) (ht : t.card ≤ s) :
    (hits b t).card * 2^b ≤ s * 2^256 := by
  have hi : (hits b t).card ≤ (t ×ˢ (univ : Finset (Fin (2^(256-b))))).card := by
    apply card_le_card_of_injOn (fun x => (keep b x, discarded b hb x))
    · intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    · intro x _ y _ he
      exact restore hb (Prod.mk.inj he).1 (Prod.mk.inj he).2
  rw [card_product,card_univ,Fintype.card_fin] at hi
  calc
    _ ≤ t.card*2^(256-b) * 2^b := Nat.mul_le_mul_right _ hi
    _ = t.card*2^256 := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel hb]
    _ ≤ _ := Nat.mul_le_mul_right _ ht

def next (w : ℝ) (b : ℕ) (t : Finset ℕ) (a : Word) :=
  if keep b a ∈ t then w*gain b else w

lemma mean {s b : ℕ} (hb : b ≤ 256) (t : Finset ℕ) (ht : t.card ≤ s)
    {w : ℝ} (hw : 1 ≤ w) :
    (∑ a : Word, next w b t a) ≤ 2^256 * (w*(1+8*(s/N)*(1/N))) := by
  have hp : 0 ≤ w := zero_le_one.trans hw
  have c : ((hits b t).card:ℝ) * 2^b ≤ (s:ℝ)*2^256 := by exact_mod_cast hit_card hb t ht
  calc
    _ = ∑ a : Word, (w + if keep b a ∈ t then w*(2^b / 2^189) else 0) := by
      apply sum_congr rfl
      intro a _
      unfold next gain
      split <;> ring
    _ = (2:ℝ)^256*w + ((hits b t).card:ℝ)*2^b*(w/2^189) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [card_univ,Fintype.card_fin]
      push_cast; unfold hits; ring
    _ ≤ (2:ℝ)^256*w + s*2^256*(w/2^189) :=
      add_le_add_right (mul_le_mul_of_nonneg_right c (by positivity)) _
    _ = _ := by unfold N; ring

-- The bound is conditional on an arbitrary history. No independence across
-- previously queried nodes or across different tree depths is used.
theorem step {s b : ℕ} (hs : s < 2^96) (hb : b ≤ 256)
    (t : Finset ℕ) (ht : t.card ≤ s) {w : ℝ} (hw : 1 ≤ w) :
    (∑ a : Word, potential (s+1) (next w b t a))
      ≤ (2:ℝ)^256*(potential s w + 257/2^139) := by
  have hm := mean hb t ht hw
  have pos : 0 < N := Npos
  have h : (s:ℝ)/N + 1/N ≤ 1 := by
    rw [← add_div, div_le_iff₀ pos,one_mul]
    unfold N
    exact_mod_cast (show s + 1 ≤ 2^96 from hs)
  have hr := cost_step (by positivity : 0 ≤ (s:ℝ)/N) (by positivity : 0 ≤ 1/N) h hw
  have hd : 1024*(1/N)/limit ≤ 257/2^139 := by norm_num [limit,N]
  let q := 2 - ((s:ℝ)/N+1/N)
  have eq : 2 - ((↑(s+1 : ℕ):ℝ)/N) = q := by unfold q; push_cast; ring
  calc
    _ = q^8 * ((∑ a : Word, next w b t a) - 2^256) / limit := by
      unfold potential raw
      simp_rw [eq]
      rw [← Finset.sum_div, ← Finset.mul_sum,sum_sub_distrib,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast; ring
    _ ≤ q^8 * (2^256 * (w*(1+8*(s/N)*(1/N))) - 2^256) / limit :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub hm le_rfl) (by positivity)) limitPos.le
    _ = 2^256 * (raw (s/N+1/N) (w*(1+8*(s/N)*(1/N)))/limit) := by
      unfold raw; change q^8 * _ / _ = 2^256 * (q^8 * _ / _); ring
    _ ≤ 2^256 * ((raw (s/N) w + 1024*(1/N))/limit) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr limitPos.le) (by positivity)
    _ ≤ _ := by
      rw [add_div]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hd _) (by positivity)

#print axioms step
#print axioms endpoint
end
end Weighted
