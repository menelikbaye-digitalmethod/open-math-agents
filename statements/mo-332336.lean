import Mathlib

/-!
# Simple poles of Padé approximants near a natural boundary

Source: https://mathoverflow.net/questions/332336/pad%C3%A9-approximants-of-power-series-with-natural-boundaries

We state the post's question about the poles of rational Padé approximants to a power
series with coefficients in `{0,1}` and the unit circle as a natural boundary. We
interpret the choice of approximants as a sequence with unbounded approximation
orders and with actual reduced denominator degrees tending to infinity.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_332336

open Filter Polynomial

/-- A binary sequence interpreted as the coefficients of a complex power series. -/
def coefficient (c : ℕ → Bool) (k : ℕ) : ℂ :=
  if c k then 1 else 0

/-- The power series has no analytic extension across any point of the unit circle. -/
def HasNaturalBoundary (c : ℕ → Bool) : Prop :=
  ∀ ξ : ℂ, ‖ξ‖ = 1 → ¬ ∃ (r : ℝ) (g : ℂ → ℂ), 0 < r ∧
    AnalyticOnNhd ℂ g (Metric.ball ξ r) ∧
    ∀ z ∈ Metric.ball ξ r, ‖z‖ < 1 → g z = ∑' k : ℕ, coefficient c k * z ^ k

/-- A normalized reduced Padé pair, with agreement through Taylor degree `m + n`. -/
def IsPadePair (c : ℕ → Bool) (m n : ℕ) (P Q : ℂ[X]) : Prop :=
  P.natDegree ≤ m ∧ Q.natDegree ≤ n ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
  ∀ k ≤ m + n,
    P.coeff k = ∑ j ∈ Finset.range (k + 1), Q.coeff j * coefficient c (k - j)

/-- Near each unit-circle point, every pole of the selected high-order approximants is simple. -/
theorem main :
    ∀ c : ℕ → Bool, HasNaturalBoundary c →
      ∃ (m n : ℕ → ℕ) (P Q : ℕ → ℂ[X]),
        Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
        Tendsto (fun j => (Q j).natDegree) atTop atTop ∧
        (∀ j, IsPadePair c (m j) (n j) (P j) (Q j)) ∧
        ∀ (ξ : ℂ) (ε : ℝ), ‖ξ‖ = 1 → 0 < ε →
          ∀ᶠ j in atTop, ∀ s ∈ Metric.ball ξ ε,
            (Q j).eval s = 0 → (Q j).derivative.eval s ≠ 0 := by
  sorry

end OMA.S_mo_332336
