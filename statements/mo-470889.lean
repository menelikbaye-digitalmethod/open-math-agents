import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# When is a degree-n homogeneous polynomial in ℂ[x₁, …, xₘ] the product of n one-forms?

Source: https://mathoverflow.net/questions/470889

For arbitrary `m` and `n`, the input is a nonzero homogeneous polynomial of degree `n`
over `ℂ`. Use multivariate irreducible factorization and check that each factor in
the resulting finite multiset has total degree one. The product on the left consists
of exactly `n` nonzero homogeneous linear forms, with equality in the polynomial ring.
At `n = 0`, the product is empty and the criterion accepts exactly the constant `1`.
-/

namespace OMA.S_mo_470889

open scoped BigOperators

theorem main :
    ∀ (m n : ℕ) (p : MvPolynomial (Fin m) ℂ), p ≠ 0 → p.IsHomogeneous n →
      ((∃ L : Fin n → MvPolynomial (Fin m) ℂ,
        (∀ i, L i ≠ 0 ∧ (L i).IsHomogeneous 1) ∧ p = ∏ i, L i) ↔
        (n = 0 → p = 1) ∧
          ∀ q ∈ UniqueFactorizationMonoid.factors p, q.totalDegree = 1) := by sorry

end OMA.S_mo_470889
