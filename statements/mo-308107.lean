import Mathlib

/-!
# Stirling permutations and Dirichlet eta values

Source: https://mathoverflow.net/questions/308107
Credit: @romechenko

The descent polynomial of Stirling permutations gives the numerator
of the generating function for a diagonal of Stirling numbers of the
second kind. That diagonal is polynomial in its running index.
Evaluating the numerator at minus one expresses its signed descent
count in terms of Dirichlet eta values at nonpositive integers.
-/

open scoped BigOperators

namespace OMA.S_mo_308107

def IsStirlingPermutation {k : ℕ} (w : Fin (2 * k) → Fin k) : Prop :=
  (∀ x : Fin k, (Finset.univ.filter (fun i => w i = x)).card = 2) ∧
  ∀ i j l : Fin (2 * k), i < j → j < l → w i = w l → w i < w j

def descents {k : ℕ} (w : Fin (2 * k) → Fin k) : ℕ :=
  (if k = 0 then 0 else 1) +
    ((Finset.univ : Finset (Fin (2 * k) × Fin (2 * k))).filter fun ij =>
      ij.2.val = ij.1.val + 1 ∧ w ij.2 < w ij.1).card

noncomputable def descentPolynomial (k : ℕ) : Polynomial ℝ := by
  classical
  exact ∑ w ∈ Finset.univ.filter IsStirlingPermutation, Polynomial.X ^ descents (k := k) w

noncomputable def diagonalPolynomial (k : ℕ) : Polynomial ℝ :=
  ∑ d ∈ Finset.range (k + 1),
    Polynomial.C ((descentPolynomial k).coeff d / ((2 * k).factorial : ℝ)) *
      ∏ r ∈ Finset.range (2 * k), (Polynomial.X + Polynomial.C ((r : ℝ) + 1 - (d : ℝ)))

noncomputable def etaValue (j : ℕ) : ℝ :=
  ((1 - (2 : ℂ) ^ (j + 1)) * riemannZeta (-(j : ℂ))).re

theorem main :
    ∀ k : ℕ, 0 < k →
      (∀ n : ℕ, (diagonalPolynomial k).eval (n : ℝ) = (Nat.stirlingSecond (n + k) n : ℝ)) ∧
      (∀ t : ℝ, |t| < 1 →
        HasSum (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n)
          ((descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1))) ∧
      (descentPolynomial k).eval (-1) =
        -(2 : ℝ) ^ (2 * k + 1) *
          (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by
  sorry

end OMA.S_mo_308107
