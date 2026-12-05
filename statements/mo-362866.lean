import Mathlib

/-!
# Kaneko-type bounds using Lehmer means of negative order

Source: https://mathoverflow.net/questions/362866
Credit: @marcusbuffett

Use the order convention of the question: the order-zero limit is
n divided by the harmonic sum for the mean, and hence the harmonic sum
for n divided by the mean.
-/

namespace OMA.S_mo_362866

noncomputable def moment (q : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 0 n, ((j + 1 : ℕ) : ℝ) ^ q

noncomputable def lehmer (q : ℝ) (n : ℕ) : ℝ := moment q n / moment (q - 1) n

theorem main :
    ∀ q : ℝ, -1 < q → q < 0 →
      ∃ n₀ : ℕ, 1 < n₀ ∧ ∀ n ≥ n₀,
        (∑ d ∈ n.divisors, (d : ℝ)) <
          Real.exp (n / lehmer q n) * Real.log (n / lehmer q n) := by sorry

end OMA.S_mo_362866
