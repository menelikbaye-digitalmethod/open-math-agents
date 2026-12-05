import Mathlib

/-!
# The example `h(x) = x^3` for the functional `G_h(u) = ∫_0^{2π} h(cos t) h(cos(t - arccos u)) dt`

For a positively homogeneous `h` the question defines
`G_h(u) = ∫_0^{2π} h(cos t) h(cos(t - arccos u)) dt` on `[-1, 1]`, and asks for a functional
relationship between `G_{h'}` and `G_h`. As an example it computes, for `h(x) = x^3`,
`G_h(u) = π u (2u^2 + 3) / 8`.

Formalized here: the definition of `G_h` and this stated closed form of `G_h` for `h(x) = x^3`, for all
`u ∈ [-1, 1]`. The second example computation in the question (for `G_{h'}` and the relation to
`(G_h)'`) is not formalized, and neither is the general question about `G_{h'}` versus `G_h`.

Source: https://mathoverflow.net/questions/391045
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_391045

/-- `G_h(u) = ∫_0^{2π} h(cos t) h(cos(t - arccos u)) dt`. -/
noncomputable def G (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), h (Real.cos t) * h (Real.cos (t - Real.arccos u))

theorem main : ∀ u : ℝ, -1 ≤ u → u ≤ 1 →
    G (fun x => x ^ 3) u = Real.pi * u * (2 * u ^ 2 + 3) / 8 := by sorry

end OMA.S_mo_391045
