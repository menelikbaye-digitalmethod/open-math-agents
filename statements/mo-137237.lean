import Mathlib

/-! # Equidistant hypersurfaces in symmetric space via exponentiation?
https://mathoverflow.net/questions/137237

The universal proposal is tested in the real hyperbolic plane
`SO₀(1,2) / SO(2)`. We use hyperboloid coordinates for its exponential
at `(1,0,0)` and the hyperbolic distance formula `arcosh` of the Lorentz
pairing `u₀v₀ - u₁v₁ - u₂v₂`. The base-to-endpoint tangent vector is `(2a,0)`;
allowing all `a > 0` covers all nonzero endpoints up to rotation.
-/
namespace OMA.S_mo_137237

noncomputable def expAtOrigin (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  (Real.cosh r, (Real.sinh r / r) * v.1, (Real.sinh r / r) * v.2)

noncomputable def hyperbolicDist (u v : ℝ × ℝ × ℝ) : ℝ :=
  Real.arcosh (u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2)

theorem main : ∀ a : ℝ, 0 < a →
    expAtOrigin '' {v : ℝ × ℝ | v.1 = a} =
      {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ q.1 ^ 2 - q.2.1 ^ 2 - q.2.2 ^ 2 = 1 ∧
        hyperbolicDist (1, 0, 0) q = hyperbolicDist (expAtOrigin (2*a, 0)) q} := by sorry

end OMA.S_mo_137237
