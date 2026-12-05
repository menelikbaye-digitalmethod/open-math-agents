import Mathlib

/-!
For the analytic ODE x' = x, Carleman linearization has diagonal entries
1,2,3,... . For every t > 0 the formal time-t diagonal entries e^(kt) are
unbounded. This is the obstruction to their defining bounded time-t
operators on ℓ², and hence to a strongly continuous semigroup there.

Source: https://mathoverflow.net/questions/236278
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_236278

theorem main : ∀ t : ℝ, 0 < t → ∀ C : ℝ, ∃ n : ℕ,
    C < Real.exp (((n : ℝ) + 1) * t) := by sorry

end OMA.S_mo_236278