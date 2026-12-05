import Mathlib

/-!
# Repeated values of a monomial (MathOverflow 459833)

Source: https://mathoverflow.net/questions/459833
Credit: Sudharsan Rajendiran

For `H, M ≥ 1` and fixed integers `(h₀, m₀) ∈ [H, 2H] × [M, 2M]`, the asker considers the number of
integer pairs `(h, m) ∈ [H, 2H] × [M, 2M]` with `m h^α = m₀ h₀^α`. For rational `α` this number is
`O((HM)^ε)` by a divisor bound, and the asker expects the same bound for irrational `α > 0`, asking
whether it holds. We state the expected (affirmative) answer: for every irrational `α > 0` and every
`ε > 0` there is a constant `C` (depending only on `α` and `ε`) bounding the count by `C (HM)^ε`.

Conventions: `H, M` are real numbers, the intervals are closed real intervals, `h^α` is `Real.rpow`
(with `h ≥ 1`), and the count is `Set.ncard` of the solution set in `ℤ × ℤ`.
-/

namespace OMA.S_mo_459833

/-- The number of integer pairs `(h, m) ∈ [H, 2H] × [M, 2M]` with `m h^α = m₀ h₀^α`. -/
noncomputable def count (α H M : ℝ) (h₀ m₀ : ℤ) : ℕ :=
  Set.ncard {p : ℤ × ℤ | H ≤ p.1 ∧ (p.1 : ℝ) ≤ 2 * H ∧ M ≤ p.2 ∧ (p.2 : ℝ) ≤ 2 * M ∧
    (p.2 : ℝ) * (p.1 : ℝ) ^ α = (m₀ : ℝ) * (h₀ : ℝ) ^ α}

theorem main :
    ∀ α : ℝ, 0 < α → Irrational α → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ H M : ℝ, 1 ≤ H → 1 ≤ M → ∀ h₀ m₀ : ℤ,
        H ≤ h₀ → (h₀ : ℝ) ≤ 2 * H → M ≤ m₀ → (m₀ : ℝ) ≤ 2 * M →
          (count α H M h₀ m₀ : ℝ) ≤ C * (H * M) ^ ε := by
  sorry

end OMA.S_mo_459833
