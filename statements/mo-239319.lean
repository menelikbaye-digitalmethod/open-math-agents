import Mathlib

/-!
The three-dimensional Gaussian is an eigenfunction of the operator
Δ−|x|² in the question, with eigenvalue −3. This supplies a concrete spectral
mode of the kernel whose Green function is sought.

Source: https://mathoverflow.net/questions/239319
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239319

noncomputable def g (x : ℝ) : ℝ := Real.exp (-(x^2/2))
noncomputable def F (x y z : ℝ) : ℝ := g x * g y * g z

theorem main : ∀ x y z : ℝ,
    deriv (deriv (fun t => F t y z)) x +
    deriv (deriv (fun t => F x t z)) y +
    deriv (deriv (fun t => F x y t)) z - (x^2+y^2+z^2)*F x y z =
      -3*F x y z := by sorry

end OMA.S_mo_239319