import Mathlib
/-! # Deformation and Representations
https://mathoverflow.net/questions/219831

For real q > 0, q ≠ 1, with the compact star convention, even the required images of the first-root generators cannot exist on a nonzero Hilbert space. `L` denotes the image of the inverse Cartan generator. Thus there is no unital bounded star representation (in particular not on the proposed ell² space). -/
namespace OMA.S_mo_219831
theorem main : ∀ (q : ℝ), 0 < q → q ≠ 1 → ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H],
 ¬ ∃ E K L : H →L[ℂ] H, IsSelfAdjoint K ∧ IsSelfAdjoint L ∧ K * L = 1 ∧ L * K = 1 ∧ E * star E - star E * E = (q - q⁻¹)⁻¹ • (K^2 + L^2) := by sorry
end OMA.S_mo_219831
