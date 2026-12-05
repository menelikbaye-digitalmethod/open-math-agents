import Mathlib

/-!
# The polynomial ring attains Macaulay’s bound

Sema Gunturkun, *A Survey on The Eisenbud-Green-Harris Conjecture*, Example 2.7.
https://arxiv.org/abs/2103.14106

In degree d the Hilbert function of the polynomial ring in n variables is
the single binomial coefficient choosing d from n + d - 1. For positive d,
the Macaulay successor of this one-term expansion chooses d + 1 from n + d,
which is exactly the Hilbert function in degree d + 1.
-/

namespace OMA.S_arxiv_2103_14106

noncomputable def hilbert (K : Type*) [Field K] (n d : ℕ) : ℕ :=
  Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K d)

theorem main : ∀ (K : Type) [Field K] (n d : ℕ), 0 < n → 0 < d →
    hilbert K n d = (n + d - 1).choose d ∧
    hilbert K n (d + 1) = ((n + d - 1) + 1).choose (d + 1) := by
  sorry

end OMA.S_arxiv_2103_14106
