import Mathlib

/-!
# Bounding linear combination of exponentially decaying functions

Source: https://mathoverflow.net/questions/60443

Let `f(x) = e^{-a|x|}` with `a > 0`, and `s(x) = ∑_{i=1}^n α_i f(x - x_i)` with real
`α_i` and `-r < x_1 < ⋯ < x_n < r`. The question asks whether there is a constant `C > 0`,
independent of the coefficients `α_i` and of `n`, such that
`∫_{-∞}^{∞} s(x)^2 dx ≤ C ∫_{-r}^{r} s(x)^2 dx`.

`main` states this claim with `C` allowed to depend on `a` and `r` only, so one `C`
serves every `n`, every choice of coefficients and every choice of points in `(-r, r)`.
-/

open MeasureTheory

namespace OMA.S_mo_60443

theorem main : ∀ a > (0 : ℝ), ∀ r > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (n : ℕ) (α x : Fin n → ℝ), StrictMono x → (∀ i, -r < x i ∧ x i < r) →
      ∫ t, (∑ i, α i * Real.exp (-a * |t - x i|)) ^ 2 ≤
        C * ∫ t in (-r)..r, (∑ i, α i * Real.exp (-a * |t - x i|)) ^ 2 := by
  sorry

end OMA.S_mo_60443
