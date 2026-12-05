import Mathlib

/-!
# Degree bounds for polynomial combinations nonvanishing on a cube sphere
Source: https://mathoverflow.net/questions/187652
Credit: @jaredwilder

READING CHOICES:
- The polynomials have real coefficients in n variables, modeled as MvPolynomial (Fin n) ℝ.
- The sphere through all cube corners {0,1}^n has center (1/2,...,1/2) and squared radius n/4.
- Both n and the number m of polynomials are positive, as in the source.
- Each original f_i has at least one zero on the sphere, matching the source's individual zero-set assumption.
- Case A is the absence of a common zero on the sphere. It is equivalent to existence of multipliers g_i with a nonvanishing sum.
- Under case A one may take g_i=f_i; hence every multiplier degree is at most its original polynomial degree.
- Case B is a common zero on the sphere; no multipliers of any degree can eliminate that common zero.
- This proves the existence criterion and a universal upper bound on degrees; it does not claim the upper bound is always minimal.
-/

namespace OMA.S_mo_187652

def onCubeSphere (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∑ j : Fin n, (x j - (1 / 2 : ℝ)) ^ 2) = (n : ℝ) / 4

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (f : Fin m → MvPolynomial (Fin n) ℝ),
        (∀ i, ∃ x : Fin n → ℝ,
          onCubeSphere n x ∧ MvPolynomial.eval x (f i) = 0) →
        ((∃ g : Fin m → MvPolynomial (Fin n) ℝ,
            (∀ i, (g i).totalDegree ≤ (f i).totalDegree) ∧
            ∀ x : Fin n → ℝ, onCubeSphere n x →
              MvPolynomial.eval x (∑ i, f i * g i) ≠ 0) ↔
         (∀ x : Fin n → ℝ, onCubeSphere n x →
            ∃ i : Fin m, MvPolynomial.eval x (f i) ≠ 0)) := by
  sorry

end OMA.S_mo_187652
