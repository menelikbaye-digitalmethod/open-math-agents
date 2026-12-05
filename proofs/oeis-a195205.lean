import OMAStatements.S_oeis_a195205
import Mathlib

/-!
# Disproof of A195205 formal statement

The formal statement `OMA.S_oeis_a195205.main` is false as stated because `cf` uses scalar
multiplication `(c m • PowerSeries.X)` in `PowerSeries (Polynomial ℤ)` instead of
`PowerSeries.C (c m) * PowerSeries.X`.

For `PowerSeries (Polynomial ℤ)`, Lean synthesizes `SMul (Polynomial ℤ) (PowerSeries (Polynomial ℤ))`
from `PowerSeries.algebraPolynomial`, which is defined via `Polynomial.coeToPowerSeries.algHom`
and maps `Polynomial.X` to `PowerSeries.X` rather than `PowerSeries.C Polynomial.X`.
Consequently:
- `c 0 • PowerSeries.X = 3 * PowerSeries.X ^ 2`,
- `PowerSeries.coeff 1 (cf N 0) = 0` for every `N : ℕ`,
- whereas `P 1 = 3 * Polynomial.X` has `X^1` coefficient `3 ≠ 0`.

Thus `n = 1` gives an immediate counterexample for all `N : ℕ`.
-/

namespace OMA.A195205Disproof

open OMA.S_oeis_a195205

private lemma c0_smul_X :
    (c 0 • (PowerSeries.X : PowerSeries (Polynomial ℤ))) = 3 * PowerSeries.X ^ 2 := by
  rw [c]
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, map_zero, add_zero]
  rw [Algebra.smul_def]
  change (Polynomial.coeToPowerSeries.algHom (Polynomial ℤ) (3 * Polynomial.X)) *
    PowerSeries.X = _
  rw [map_mul, map_ofNat]
  simp [Polynomial.coeToPowerSeries.algHom]
  ring

private lemma coeff_one_cf_zero (N : ℕ) : PowerSeries.coeff 1 (cf N 0) = 0 := by
  cases N with
  | zero =>
    simp [cf]
  | succ N =>
    have hmul : (1 - (c 0 • PowerSeries.X) * cf N 1) * cf (N + 1) 0 = 1 := by
      simp only [cf]
      apply PowerSeries.mul_invOfUnit
      rw [c0_smul_X]
      simp
    have h1 := congr_arg (PowerSeries.coeff 1) hmul
    rw [c0_smul_X] at h1
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h1
    have h2 : PowerSeries.coeff 1 (3 * PowerSeries.X ^ 2 * cf N 1 * cf (N + 1) 0) = 0 := by
      have hre : 3 * PowerSeries.X ^ 2 * cf N 1 * cf (N + 1) 0 =
          PowerSeries.X * (PowerSeries.X * (3 * cf N 1 * cf (N + 1) 0)) := by ring
      rw [hre, PowerSeries.coeff_succ_X_mul]
      simp
    rw [h2, sub_zero] at h1
    exact h1

end OMA.A195205Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a195205.main) := by
  intro h
  obtain ⟨N0, hN0⟩ := h 1
  have h1 := hN0 N0 le_rfl
  rw [OMA.A195205Disproof.coeff_one_cf_zero] at h1
  have hP1 : (OMA.S_oeis_a195205.P 1).coeff 1 = 3 := by
    simp [OMA.S_oeis_a195205.P]
  have h0 : (OMA.S_oeis_a195205.P 1).coeff 1 = 0 := by
    rw [← h1]
    simp
  omega
