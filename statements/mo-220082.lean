import Mathlib

namespace OMA.S_mo_220082

/-- https://mathoverflow.net/questions/220082
For an orthonormal family, a weighted energy bound and a lower bound R on the
weights imply that the squared norm of any finite tail is at most E/R. This
is the spectral-tail estimate behind a Rellich argument; spinors, the sphere,
and compactness of the embedding are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : ℕ → H) (a w : ℕ → ℝ) (s : Finset ℕ) (R E : ℝ),
    Orthonormal ℝ ψ → 0 < R → (∀ i ∈ s, R ≤ w i) →
    (∑ i ∈ s, w i * (a i) ^ 2) ≤ E →
    ‖∑ i ∈ s, a i • ψ i‖ ^ 2 ≤ E / R := by
  sorry

end OMA.S_mo_220082