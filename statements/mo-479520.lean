import Mathlib
/-! # Mapping class group of non-orientable three manifold
https://mathoverflow.net/questions/479520
The Klein bottle is the mapping torus of inversion on the circle. -/
namespace OMA.S_mo_479520
def seam (a b : ℝ × Circle) : Prop := b = (a.1 + 2 * Real.pi, a.2⁻¹)
abbrev K := Quot seam
abbrev M := K × Circle
/-- Infinitely many distinct isotopy classes, distinguished even up to homotopy. -/
theorem main : ∃ f : ℕ → M ≃ₜ M, ∀ i j, ContinuousMap.Homotopic (⟨f i, (f i).continuous⟩ : C(M,M)) ⟨f j, (f j).continuous⟩ → i = j := by sorry
end OMA.S_mo_479520
