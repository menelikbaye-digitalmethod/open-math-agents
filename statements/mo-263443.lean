import Mathlib
namespace OMA.S_mo_263443
/-- Title: 2D laplace equation with Robin boundary condition (Green function).
Source: https://mathoverflow.net/questions/263443

No constant reflected-image coefficient satisfies a nontrivial homogeneous Robin
condition. For a source at `(a,0)`, the logarithmic fundamental solution plus its
image is `log ((x-a)^2+y^2) + c*log ((x+a)^2+y^2)` (up to the common factor
`1/(4π)`). The expression below is its boundary value plus `A` times its
positive-x normal derivative. The opposite normal convention replaces `A` by `-A`.
-/
theorem main : ∀ a A : ℝ, 0 < a → A ≠ 0 →
    ¬ ∃ c : ℝ, ∀ y : ℝ,
      (1 + c) * Real.log (a ^ 2 + y ^ 2) +
        A * (2 * a * (c - 1) / (a ^ 2 + y ^ 2)) = 0 := by
  sorry
end OMA.S_mo_263443
