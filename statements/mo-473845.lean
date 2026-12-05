import Mathlib

/-! # Laplace operators that give S^d eigenvalues that are perfect squares
Source: https://mathoverflow.net/questions/473845

Use the multiplication-operator version of the spectral theorem. `U` is the
spectral representation of the nonnegative Laplace–Beltrami operator on the
scalar L² space `H` of the manifold; `s` is its spectral variable. The graph
below transports the maximal-domain multiplication operator back to `H`.
This works also for continuous spectrum. Only the spherical specialization
uses the known point spectrum stated in the question.
-/
namespace OMA.S_mo_473845
open MeasureTheory

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace X] {μ : Measure X}

/-- Graph of an unbounded spectral multiplier in the given unitary representation.
The second vector must also lie in the Hilbert space, imposing the L² domain. -/
def graph (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (s : X → ℝ) (u v : H) : Prop :=
  ∀ᵐ x ∂μ, (U v) x = s x * (U u) x

def eigenvalues (G : H → H → Prop) : Set ℝ :=
  {t | ∃ u : H, u ≠ 0 ∧ G u (t • u)}

noncomputable def symbol (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (t + (((d : ℝ) - 1) / 2)^2) - ((d : ℝ) - 1) / 2)^2

/-- For any nonnegative Laplacian in spectral representation, construct a
Laplace-like operator by spectral calculus, and determine its point spectrum
in particular on the round d-sphere. -/
theorem main : ∀ (d : ℕ), 1 ≤ d → ∀ (U : H ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
    (s : X → ℝ), Measurable s → (∀ᵐ x ∂μ, 0 ≤ s x) →
    eigenvalues (graph U (symbol d ∘ s)) = symbol d '' eigenvalues (graph U s) ∧
    (eigenvalues (graph U s) = Set.range (fun k : ℕ => (k : ℝ) * ((k : ℝ) + d - 1)) →
      eigenvalues (graph U (symbol d ∘ s)) = Set.range (fun k : ℕ => (k : ℝ)^2)) := by
  sorry

end OMA.S_mo_473845
