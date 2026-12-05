import Mathlib

/-!
# Invariant subspaces of a single nilpotent Jordan block

Marvin Anas Hahn, Gabriele Nebe, Mima Stanojkovski, and Bernd Sturmfels,
*Subspaces Fixed by a Nilpotent Matrix*, invariant-subspace classification
in Proposition 21. https://arxiv.org/abs/2207.00802

Identify a single Jordan block on an n-dimensional vector space with the
backward shift on polynomials of degree less than n. The shift deletes the
constant term and divides by X. Every invariant subspace is precisely the
space of polynomials of degree less than ℓ for a unique ℓ ≤ n.
-/

namespace OMA.S_arxiv_2207_00802

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (S : Submodule K (Polynomial K)),
    S ≤ Polynomial.degreeLT K n →
    (∀ p ∈ S, p.divX ∈ S) →
    ∃! ℓ : ℕ, ℓ ≤ n ∧ S = Polynomial.degreeLT K ℓ := by
  sorry

end OMA.S_arxiv_2207_00802
