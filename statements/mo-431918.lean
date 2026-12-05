import Mathlib

/-!
# Mixed moments of zonal spherical harmonics with nearly orthogonal axes

Source: https://mathoverflow.net/questions/431918

For axes with pairwise absolute inner products at most $\delta$, the proposed
bound for the product moment is a power of $s\delta$ with exponent at least a
universal positive constant times the total degree. We state the bound in the
small-$s\delta$ regime, with the prefactor allowed to depend on the number of
factors and their degrees. Together with $\delta\geq d^{-1/2}$ this imposes
$s\ll d$ as the dimension grows. The harmonics have unit $L^2$ norm for uniform
probability on the sphere and can have either sign.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_431918

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- Surface measure on the sphere divided by its total mass. -/
noncomputable def sphereProbability (d : ℕ) : Measure (Sphere d) :=
  let σ := (volume : Measure (Space d)).toSphere
  (σ Set.univ)⁻¹ • σ

/-- A normalized zonal spherical harmonic is the restriction of a homogeneous harmonic
polynomial whose values on the sphere depend only on the inner product with the axis. -/
def IsZonal {d : ℕ} (a : Sphere d) (k : ℕ) (Z : Sphere d → ℝ) : Prop :=
  (∃ P : MvPolynomial (Fin d) ℝ,
    P.IsHomogeneous k ∧ (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 ∧
      ∀ x : Sphere d, Z x = MvPolynomial.eval ((x : Space d).ofLp) P) ∧
  (∀ x y : Sphere d,
    ⟪(x : Space d), (a : Space d)⟫ = ⟪(y : Space d), (a : Space d)⟫ → Z x = Z y) ∧
  (∫ x, Z x ^ 2 ∂(sphereProbability d)) = 1

theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (s : ℕ) (k : Fin s → ℕ), 0 < s →
        ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (δ : ℝ), 2 ≤ d →
          (Real.sqrt d)⁻¹ ≤ δ → (s : ℝ) * δ ≤ 1 / 2 →
          ∀ (a : Fin s → Sphere d) (Z : Fin s → Sphere d → ℝ),
            (∀ i j, i ≠ j → |⟪(a i : Space d), (a j : Space d)⟫| ≤ δ) →
            (∀ i, IsZonal (a i) (k i) (Z i)) →
            |∫ x, ∏ i, Z i x ∂(sphereProbability d)| ≤
              C * ((s : ℝ) * δ) ^ (c * ∑ i, (k i : ℝ)) := by
  sorry

end OMA.S_mo_431918
