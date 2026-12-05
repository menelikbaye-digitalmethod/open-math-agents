import Mathlib

/-! # Axioms for zeta function of a scheme

Source: https://mathoverflow.net/questions/102729

An explicit set of coefficient axioms characterizing the zeta function as a
formal Taylor series. The theorem works with arbitrary point counts, and
hence in particular with N(r) = #X(F_{q^r}) for a finite-type scheme over F_q.
The value N(0) is irrelevant. The usual point-count definition is
exp(∑_{r≥1} N(r) T^r/r). All series are formal, with rational coefficients.
-/

namespace OMA.S_mo_102729

/-- The logarithm in the usual point-count definition of the zeta series. -/
noncomputable def pointLog (N : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (N n : ℚ) / n

/-- The usual zeta series: the formal exponential of the point-count logarithm. -/
noncomputable def zeta (N : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.subst (pointLog N) (PowerSeries.exp ℚ)

/-- The constant coefficient and all the positive-degree coefficient axioms
characterize the usual zeta series. -/
theorem main : ∀ (N : ℕ → ℕ) (Z : PowerSeries ℚ),
    Z = zeta N ↔ PowerSeries.coeff 0 Z = 1 ∧
      ∀ n : ℕ, (n + 1 : ℚ) * PowerSeries.coeff (n + 1) Z =
        ∑ i ∈ Finset.range (n + 1), (N (i + 1) : ℚ) * PowerSeries.coeff (n - i) Z := by
  sorry

end OMA.S_mo_102729
