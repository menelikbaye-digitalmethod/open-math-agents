import Mathlib

/-!
# Minimizing the L1 norm of odd-term trigonometric polynomial

Source: https://mathoverflow.net/questions/260077
Credit: @yhay81

The question asks to minimize
`∫₀¹ |sin(2πt) + Σ_{k ∈ {3,5,...,2K-1}} a_k sin(2πkt)| dt` over the coefficients `a_k`. It notes
that in `L²` the minimum is at `a_k = 0`, and reports: "I have done Matlab experiments that show
some reduction of the `L¹` norm by carefully selecting the values for `a₃` and `a₅`". That claim
is stated here: there are `a₃, a₅` with
`∫₀¹ |sin(2πt) + a₃ sin(6πt) + a₅ sin(10πt)| dt < ∫₀¹ |sin(2πt)| dt`,
so the `L¹` minimum is not attained at `a_k = 0`.

Not stated here: the actual request for an analytic formula for the optimal coefficients.
-/

namespace OMA.S_mo_260077

open Real

theorem main :
    ∃ a₃ a₅ : ℝ,
      ∫ t in (0 : ℝ)..1, |sin (2 * π * t) + a₃ * sin (6 * π * t) + a₅ * sin (10 * π * t)| <
        ∫ t in (0 : ℝ)..1, |sin (2 * π * t)| := by
  sorry

end OMA.S_mo_260077
