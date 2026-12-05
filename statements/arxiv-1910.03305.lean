import Mathlib

/-!
# Determinantal equations for fitting a single polynomial

Oliver Gäfvert, *Computational complexity of learning algebraic varieties*,
Proposition 4.1.
https://arxiv.org/abs/1910.03305

Fix the monomials of a polynomial in n variables with k coefficients.
The coefficient vector is interpreted projectively. The Zariski closure of the
configurations admitting such a vector is cut out by the k by k minors of the
monomial evaluation matrix.
-/

namespace OMA.S_arxiv_1910_03305

open scoped BigOperators
open MvPolynomial

noncomputable def monomialMatrix {m n k : ℕ} (a : Fin k → Fin n → ℕ) :
    Matrix (Fin m) (Fin k) (MvPolynomial (Fin m × Fin n) ℂ) :=
  fun i j => ∏ t, X (i, t) ^ a j t

def fittingConfigurations {m n k : ℕ} (a : Fin k → Fin n → ℕ) :
    Set (Fin m × Fin n → ℂ) :=
  {x | ∃ β : Fin k → ℂ, β ≠ 0 ∧
    ((monomialMatrix a).map (aeval x)).mulVec β = 0}

noncomputable def minorIdeal {m n k : ℕ} (a : Fin k → Fin n → ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) ℂ) :=
  Ideal.span (Set.range fun rows : Fin k ↪ Fin m => ((monomialMatrix a).submatrix rows id).det)

theorem main : ∀ {m n k : ℕ} (a : Fin k → Fin n → ℕ),
    zeroLocus ℂ (vanishingIdeal ℂ (fittingConfigurations (m := m) a)) =
      zeroLocus ℂ (minorIdeal (m := m) a) := by
  sorry

end OMA.S_arxiv_1910_03305
