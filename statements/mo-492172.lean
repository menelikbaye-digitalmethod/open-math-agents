import Mathlib

/-!
# Approximate identities for Fourier algebras without a norm bound

Source: https://mathoverflow.net/questions/492172

Does the Fourier algebra $A(G)$ of every locally compact group have an approximate
identity in the weak topology, with no bound on the norms of its elements? For
each finite family of functions, the possible tuples of errors form a convex set.
Its weak and norm closures coincide, so we state the equivalent norm approximation
condition on each finite family. We use Eymard's description of $A(G)$ by
single coefficients of the left regular representation, with the norm given by
the infimum of the products of the two vector norms over all such representations.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_492172

open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- The coefficient of the left regular representation at two $L^2(G)$ vectors. -/
noncomputable def coefficient (μ : Measure G) (ξ η : Lp ℂ 2 μ) (g : G) : ℂ :=
  ∫ x, ξ (g⁻¹ * x) * star (η x) ∂μ

/-- Membership in the Fourier algebra for the given left Haar measure. -/
def InFourierAlgebra (μ : Measure G) (f : G → ℂ) : Prop :=
  ∃ ξ η : Lp ℂ 2 μ, f = coefficient μ ξ η

/-- The Fourier algebra norm of $f$ is strictly less than $\varepsilon$. -/
def FourierNormLt (μ : Measure G) (f : G → ℂ) (ε : ℝ) : Prop :=
  ∃ ξ η : Lp ℂ 2 μ, f = coefficient μ ξ η ∧ ‖ξ‖ * ‖η‖ < ε

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G),
      μ.IsHaarMeasure → μ.Regular →
      ∀ (n : ℕ) (f : Fin n → G → ℂ), (∀ i, InFourierAlgebra μ (f i)) →
        ∀ ε : ℝ, 0 < ε → ∃ u : G → ℂ, InFourierAlgebra μ u ∧
          ∀ i, FourierNormLt μ (fun x ↦ u x * f i x - f i x) ε := by
  sorry

end OMA.S_mo_492172
