import Mathlib

/-!
# Descending chains of bivariate polynomial subalgebras
The intersection is the ground field exactly when, for every degree bound, one
stage contains no nonconstant polynomial of that degree or less. The degree
bound is uniform over all polynomials at that stage. The ground field is the
bottom subalgebra.

Source: https://mathoverflow.net/questions/310532
-/

namespace OMA.S_mo_310532


theorem main : ∀ (k : Type) [Field k] [CharZero k]
    (R : ℕ → Subalgebra k (MvPolynomial (Fin 2) k)), Antitone R → R 0 = ⊤ →
    (∀ i, ringKrullDim (R i) = 2) →
    ((⨅ i, R i) = ⊥ ↔ ∀ d : ℕ, ∃ n : ℕ, ∀ f ∈ R n, f.totalDegree ≤ d →
      f ∈ (⊥ : Subalgebra k (MvPolynomial (Fin 2) k))) := by sorry

end OMA.S_mo_310532
