import Mathlib

open MeasureTheory Set Filter Complex
open scoped Real FourierTransform Convolution Topology

/-!
MathOverflow 471518 asks why a residue computation of the inverse Laplace transform
of `F(s-a)/F(s)` can appear discontinuous at `a = 0`. On a common right vertical
line, the Fourier identity represents the inverse tilted by `exp(-c*t)`, with
`1` the transform of the mass-one Dirac measure at zero. The L¹ bound is the
variation of the tilted inverse minus that atom. The finite root lists represent
arbitrary nonzero rational functions over the complex numbers, with multiplicity.
See https://mathoverflow.net/questions/471518/.
-/

namespace OMA.S_mo_471518

/-- Root-list representation of a nonzero rational function, with multiplicities. -/
noncomputable def rational (k : ℂ) (zeros poles : List ℂ) (s : ℂ) : ℂ :=
  k * (zeros.map fun r => s - r).prod / (poles.map fun r => s - r).prod

/-- The exponentially tilted inverse on Re(s) = c of the shifted rational ratio is an
atom at zero of mass one plus a causal integrable density. Its distance in total variation
from the atom is bounded explicitly. The atom is forced in any such Fourier decomposition.
For general nonrational F, even a pure delay makes the atomic mass depend on a. -/
theorem main :
    (∀ (k : ℂ), k ≠ 0 → ∀ (zeros poles : List ℂ) (c δ : ℝ), 0 < δ →
      (∀ r ∈ zeros, r.re ≤ c - δ) → (∀ r ∈ poles, r.re + 1 ≤ c - δ) →
      ∃ g : ℝ → ℝ → ℂ, g 0 = 0 ∧
        Tendsto (fun a : ℝ => ∫ t : ℝ, ‖g a t‖) (𝓝 0) (𝓝 0) ∧
        ∀ a : ℝ, |a| ≤ 1 →
          Integrable (g a) ∧ (∀ t ≤ 0, g a t = 0) ∧
          (∫ t : ℝ, ‖g a t‖) ≤ (1 + |a| / δ) ^ (zeros.length + poles.length) - 1 ∧
          (∀ y : ℝ,
            1 + 𝓕 (g a) (y / (2 * Real.pi)) =
              rational k zeros poles ((c : ℂ) + y * I - a) /
                rational k zeros poles ((c : ℂ) + y * I)) ∧
          (∀ (b : ℂ) (f : ℝ → ℂ), Integrable f →
            (∀ y : ℝ, b + 𝓕 f (y / (2 * Real.pi)) =
              rational k zeros poles ((c : ℂ) + y * I - a) /
                rational k zeros poles ((c : ℂ) + y * I)) → b = 1)) ∧
    (∀ (κ a : ℝ) (s : ℂ),
      Complex.exp (-(κ : ℂ) * (s - a)) / Complex.exp (-(κ : ℂ) * s) =
        Complex.exp ((κ : ℂ) * a)) := by
  sorry

end OMA.S_mo_471518
