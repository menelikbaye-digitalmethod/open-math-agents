import Mathlib

/-!
# Weighted Euler identity and the Jacobian ideal

Marc Levine, Simon Pepin Lehalleur, and Vasudevan Srinivas, *Euler characteristics of
homogeneous and weighted-homogeneous hypersurfaces*, Section 4, modified Euler equation
and its consequence for the ideal of partial derivatives.
https://arxiv.org/abs/2101.00482

The weighted sum of the products of the variables with their partial derivatives equals
the polynomial times its weighted degree. When that degree is nonzero in the field, adjoining
the equation of the hypersurface to the Jacobian ideal leaves the ideal unchanged.
-/

namespace OMA.S_arxiv_2101_00482

open MvPolynomial

theorem main : ∀ {k ι : Type*} [Field k] [Fintype ι]
    (w : ι → ℕ) (e : ℕ) (F : MvPolynomial ι k), F.IsWeightedHomogeneous w e →
    (∑ i : ι, w i • (X i * pderiv i F)) = e • F ∧
    ((e : k) ≠ 0 →
      Ideal.span (insert F (Set.range fun i ↦ pderiv i F)) =
        Ideal.span (Set.range fun i ↦ pderiv i F)) := by
  sorry

end OMA.S_arxiv_2101_00482
