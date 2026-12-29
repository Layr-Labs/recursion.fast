import ProjectedScalar
import QuadRepair

-- OuterPrice.lean
section
namespace ProjectedOuterRecovery
open Finset Lvm6.ProjectedLedger
private theorem selections (n:ℕ) :
    bin n 0 + bin n 1 + bin n 2 = ∑ j∈range 3,n.choose j:=by
  simp only [bin_eq,sum_range_succ,sum_range_zero,zero_add]
private theorem errors (n p:ℕ) :
    bin n 1 + bin n 2*p + bin n 3*p^2 + bin n 4*p^3 =
      ∑ j∈range 4,n.choose (j+1)*p^j:=by
  simp only [bin_eq,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
private theorem rational (u n a b p:ℕ) (hn:0 < n) (hp:0 < p)
    (ha:u * p^3≤a * (b * (20^3 * n))) :
    (u:ℚ) / n≤((a * b:ℕ):ℚ) * (20 / (p:ℚ))^3:=by
  have hq:(0:ℚ) < p:=by exact_mod_cast hp
  have hc:(0:ℚ) < n:=by exact_mod_cast hn
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ hc (pow_pos hq 3)]
  rw [← mul_assoc,← mul_assoc] at ha
  exact_mod_cast ha
theorem parity_fraction (c N:ℕ) (hn:0 < N)
    (h:c * (2^128)^3≤(940 * ∑ i∈range 3,(2^22).choose i) *
      ((∑ j∈range 4,(84186:ℕ).choose (j+1)*(2^32)^j) * (20^3 * N))) :
    (c:ℚ) / N≤parity:=by
  simp only [parity,selections,errors,Stage.size,Stage.n]
  exact rational _ _ _ _ _ hn (by decide) h
end ProjectedOuterRecovery
end

-- OuterLeanPrice.lean
section
namespace ProjectedOuterRecovery
open Finset
theorem fraction_bound (c N:ℕ) (hn:0 < N)
    (h:c * (2^128)^3≤(940 * ∑ i∈range 3,(2^22).choose i) *
      (Quad.Sparse.bound 84186 (2^32) * (20^3 * N))) :
    (c:ℚ) / N≤Lvm6.ProjectedLedger.parity:=by
  exact parity_fraction c N hn h
theorem charge {α:Type} [Fintype α] [Nonempty α] (C:Finset α) (b:ℕ)
    (hb:b=Quad.Sparse.bound 84186 (2^32) * (20^3 * Fintype.card α))
    (h:C.card * (2^128)^3≤(940 * ∑ i∈range 3,(2^22).choose i) * b) :
    ProjectedScalar.fraction C≤Lvm6.ProjectedLedger.parity:=by
  subst b
  exact fraction_bound C.card (Fintype.card α) Fintype.card_pos h
theorem transport {α β:Type} [Fintype α] [Fintype β] (e:α ≃ β) (C:Finset β) :
    ProjectedScalar.fraction (C.map e.symm.toEmbedding)=ProjectedScalar.fraction C:=by
  rw [ProjectedScalar.fraction,ProjectedScalar.fraction,card_map,Fintype.card_congr e]
end ProjectedOuterRecovery
end
