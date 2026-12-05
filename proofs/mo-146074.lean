import OMAStatements.S_mo_146074
import Mathlib
open OMA.S_mo_146074 Polynomial

private lemma scaled_eq : scaled = monomial 2 (y^2) - monomial 3 (x^3) := by
  simp only [scaled, cusp, mul_pow, ← map_pow, ← C_mul_X_pow_eq_monomial]

private lemma initial_eq : scaled.trailingCoeff = y^2 := by
  have hc (i : ℕ) : scaled.coeff i = (if 2 = i then y^2 else 0) - (if 3 = i then x^3 else 0) := by rw [scaled_eq]; simp [coeff_monomial]
  have h2 : scaled.coeff 2 ≠ 0 := by simp [hc,y]
  have hl := natTrailingDegree_le_of_ne_zero h2
  have hn : scaled ≠ 0 := by intro h; simpa [h] using h2
  have hh := coeff_natTrailingDegree_ne_zero.mpr hn
  have hd : scaled.natTrailingDegree = 2 := by
    by_contra h
    simp [hc, Ne.symm h, show 3 ≠ scaled.natTrailingDegree by omega] at hh
  simp [trailingCoeff, hd,hc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146074.main) := by
  rintro ⟨e⟩
  let q := Ideal.Quotient.mk (Ideal.span {scaled.trailingCoeff})
  have hz : q y ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, initial_eq]
    exact Ideal.subset_span (by simp)
  have hn : q y ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, initial_eq, Ideal.mem_span_singleton] at h
    have hh := Polynomial.X_pow_dvd_iff.mp h 1 (by decide)
    simpa [y] using hh
  apply hn
  apply e.symm.injective
  have h := congrArg e.symm hz
  simpa [pow_two] using h
