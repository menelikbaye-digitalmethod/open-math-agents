import OMAStatements.S_oeis_a287191
open OMA.S_oeis_a287191 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - 101 * X ^ 2 + 10 * X ^ 3 + 11100 * X ^ 4 - 11000 * X ^ 6)
    (hrule : ∀ n : ℕ, 4 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) : False := by
  let f := PowerSeries.mk a
  have hp : (1 : ℤ) • (f * X ^ 0)
      + (-101 : ℤ) • (f * X ^ 2)
      + (100 : ℤ) • (f * X ^ 4) =
      (1 : ℤ) • X ^ 0
      + (1 : ℤ) • X ^ 1
      + (-101 : ℤ) • X ^ 2
      + (10 : ℤ) • X ^ 3
      + (11100 : ℤ) • X ^ 4
      + (-11000 : ℤ) • X ^ 6 := by
    convert hg using 1 <;> simp only [f, zsmul_eq_mul] <;> push_cast <;> ring
  have hc := congrArg (coeff 6) hp
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  grind
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287191.main) := by
  intro h
  exact coefficient_contradiction a h.1 h.2.2
