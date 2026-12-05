import Mathlib

/-! # Twisting holomorphic vector bundles and Euler characteristics
https://mathoverflow.net/questions/343200

Numerical HRR formulation. In the rational even cohomology ring A, c is c₁(L), u is ch(V)Td(M), and integral is integration over M. The two characteristic-number identities used below are HRR (with exp(n c) truncated in complex dimension d) and the top-degree identity from the degree-zero component of u. Positivity of L gives the positive top self-intersection. h n k denotes the dimension of twisted Dolbeault cohomology in degree (0,k). -/
namespace OMA.S_mo_343200

theorem main : ∀ (A : Type*) [CommRing A] [Algebra ℚ A] (d r : ℕ) (c u : A)
    (integral : A →ₗ[ℚ] ℚ) (h : ℕ → ℕ → ℕ), 0 < r → 0 < integral (c ^ d) →
    integral (u * c ^ d) = (r : ℚ) * integral (c ^ d) →
    (∀ n : ℕ, (∑ k ∈ Finset.range (d+1), (-1 : ℚ)^k * h n k) =
      integral (∑ j ∈ Finset.range (d+1), ((n : ℚ)^j / j.factorial) • (u * c^j))) →
    ∃ N : ℕ, ∀ n ≥ N, (∑ k ∈ Finset.range (d+1), (-1 : ℚ)^k * h n k) ≠ 0 := by sorry
end OMA.S_mo_343200
