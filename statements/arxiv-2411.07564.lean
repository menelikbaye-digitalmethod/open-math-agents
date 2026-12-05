import Mathlib

/-!
# Three-term recurrences for the Bessel Wronskian-type functions of the clamped round plate

Source: https://arxiv.org/abs/2411.07564, Proposition 2.3 and Theorem 3.1 (Dan Mangoubi and
Daniel Rosenblatt, "On multiplicity bounds for eigenvalues of the clamped round plate")

Let J_m and I_m be the Bessel function and the modified Bessel function of the first kind, given
by the power series of Section 2 of the paper, and put W_m = I_{m-1} J_m - I_m J_{m-1}
(equation (3)), F_m(x) = I_m(x) / (x I_{m-1}(x)) (Definition 2.4) and
G_m(x) = I_m(x) / (x I_{m+1}(x)). Proposition 2.3 records the classical recursions
J_{m+1} = (2m/x) J_m - J_{m-1} and I_{m+1} = -(2m/x) I_m + I_{m-1}. Theorem 3.1 is the pair of
three-term recurrences
W_{m+1} = 2m F_m W_m - (1 - 2m F_m) W_{m-1} and W_{m-1} = 2m G_m W_m - (1 + 2m G_m) W_{m+1}.

Modelling notes. The paper takes the order m rational and reads the identities as identities of
meromorphic functions on the slit plane; here they are stated pointwise for every real order m
(in particular every rational one) and every real x > 0, with the hypothesis that the denominator
of F_m, respectively G_m, does not vanish at x. The paper drops the terms of the series at which
the Gamma function has a pole; in Mathlib `Real.Gamma` vanishes at the non-positive integers and
division by zero is zero, so exactly those terms vanish. The question on eigenvalue multiplicities
that motivates the paper is not what is stated here.
-/

namespace OMA.S_arxiv_2411_07564

/-- The Bessel function of the first kind of real order `m`, by its power series. -/
noncomputable def besselJ (m x : ℝ) : ℝ :=
  (x / 2) ^ m *
    ∑' k : ℕ, (-1) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * (x / 2) ^ (2 * k)

/-- The modified Bessel function of the first kind of real order `m`, by its power series. -/
noncomputable def besselI (m x : ℝ) : ℝ :=
  (x / 2) ^ m *
    ∑' k : ℕ, 1 / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * (x / 2) ^ (2 * k)

/-- The function `W_m = I_{m-1} J_m - I_m J_{m-1}` of equation (3). -/
noncomputable def W (m x : ℝ) : ℝ :=
  besselI (m - 1) x * besselJ m x - besselI m x * besselJ (m - 1) x

/-- The quotient `F_m(x) = I_m(x) / (x I_{m-1}(x))` of Definition 2.4. -/
noncomputable def F (m x : ℝ) : ℝ := besselI m x / (x * besselI (m - 1) x)

/-- The quotient `G_m(x) = I_m(x) / (x I_{m+1}(x))` of Theorem 3.1. -/
noncomputable def G (m x : ℝ) : ℝ := besselI m x / (x * besselI (m + 1) x)

theorem main : ∀ m x : ℝ, 0 < x →
    besselJ (m + 1) x = 2 * m / x * besselJ m x - besselJ (m - 1) x ∧
    besselI (m + 1) x = -(2 * m / x) * besselI m x + besselI (m - 1) x ∧
    (besselI (m - 1) x ≠ 0 →
      W (m + 1) x = 2 * m * F m x * W m x - (1 - 2 * m * F m x) * W (m - 1) x) ∧
    (besselI (m + 1) x ≠ 0 →
      W (m - 1) x = 2 * m * G m x * W m x - (1 + 2 * m * G m x) * W (m + 1) x) := by
  sorry

end OMA.S_arxiv_2411_07564
