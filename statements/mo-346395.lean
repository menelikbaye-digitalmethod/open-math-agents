import Mathlib

namespace OMA.S_mo_346395

theorem main : ∀ {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (B : A →ₗ[k] A →ₗ[k] k) (m : ℕ) (p : A),
    𝒜 0 = Submodule.span k {(1 : A)} →
    𝒜 m ≠ ⊥ →
    (∀ n : ℕ, m < n → 𝒜 n = ⊥) →
    (∀ a b c : A, B (a * b) c = B a (b * c)) →
    (∀ x : A, (∀ y : A, B x y = 0) → x = 0) →
    p ≠ 0 →
    (∀ a : A, ∃ c : k, a * p = c • p) →
    (∀ a : A, ∃ c : k, p * a = c • p) →
    p ∈ 𝒜 m := by
  sorry

end OMA.S_mo_346395
