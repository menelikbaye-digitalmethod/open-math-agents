import Mathlib
/-! # Unobstructed deformations of Hamiltonian manifolds
https://mathoverflow.net/questions/395052

The arbitrary-degree contraction question, for constant holomorphic forms at q = 0.
A constant form on complex affine space also descends to the standard complex torus.
Failure to hit a constant target even at one point precludes surjectivity on sections.
-/
namespace OMA.S_mo_395052

theorem main : ∀ (n k : ℕ), 0 < n → 0 < k → k + 1 ≤ n →
    ∀ (ω : (Fin n → ℂ) [⋀^Fin (k+1)]→ₗ[ℂ] ℂ),
    Function.Injective ω.curryLeft → Function.Surjective ω.curryLeft := by sorry
end OMA.S_mo_395052
