import Mathlib

/-!
# A division of real analytic functions

Source: https://mathoverflow.net/questions/437819/a-division-of-real-analytic-functions
Credit: @romechenko

The approximation hypothesis is global on the real Banach space. The
factorization is only required near the origin, with a continuous
quotient defined on the entire space.
-/

namespace OMA.S_mo_437819

open Filter
open scoped Topology

universe u

theorem main :
    ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∀ f g : X → ℝ,
        AnalyticOnNhd ℝ f Set.univ →
        AnalyticOnNhd ℝ g Set.univ →
        (∀ n : ℕ, ∃ (C : ℝ) (h : X → ℝ),
          0 < C ∧ AnalyticOnNhd ℝ h Set.univ ∧
            ∀ x : X, |f x - h x * g x| ≤ C * ‖x‖ ^ (n + 1)) →
        ∃ h : X → ℝ, Continuous h ∧
          ∀ᶠ x in 𝓝 (0 : X), f x = h x * g x := by
  sorry

end OMA.S_mo_437819
