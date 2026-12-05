import Mathlib

/-!
# A counterbalancing trigonometric sum inequality

Source: https://mathoverflow.net/questions/436512
Credit: @JeremyDevs

Question (MathOverflow 436512, Iosif Pinelis, 2022). Is it true that
`s_{n,k} := ∑_{j=1}^{n-1} r_{n,k,j} < 0` for all natural `n ≥ 2` and all natural
`k ∈ {1, …, n-1}`, where `r_{n,k,j} := x_{n,2j} / (y_{n,k,j} y_{n,k+1,j})`,
`x_{n,j} := sin^2(π j / (2n))` and `y_{n,k,j} := 2 x_{n,j} - x_{n,k-1} - x_{n,k}`?

`main` states the inequality (the expected affirmative answer).

Conventions:
* `x n t = sin^2(π t / (2n))` is defined for a real index `t`, so that the index `k - 1` is
  computed in `ℝ` (no truncated subtraction); `y` and `r` take natural indices `k, j`.
* The denominators do not vanish for `1 ≤ k ≤ n - 1`, `1 ≤ j ≤ n - 1` (as noted at the source,
  `r_{n,k,k} < 0` and `r_{n,k,j} > 0` for `j ≠ k`).
-/

namespace OMA.S_mo_436512

/-- `x_{n,t} = sin^2(π t / (2n))`. -/
noncomputable def x (n : ℕ) (t : ℝ) : ℝ := Real.sin (Real.pi * t / (2 * (n : ℝ))) ^ 2

/-- `y_{n,k,j} = 2 x_{n,j} - x_{n,k-1} - x_{n,k}`. -/
noncomputable def y (n k j : ℕ) : ℝ := 2 * x n (j : ℝ) - x n ((k : ℝ) - 1) - x n (k : ℝ)

/-- `r_{n,k,j} = x_{n,2j} / (y_{n,k,j} y_{n,k+1,j})`. -/
noncomputable def r (n k j : ℕ) : ℝ := x n (2 * (j : ℝ)) / (y n k j * y n (k + 1) j)

/-- `∑_{j=1}^{n-1} r_{n,k,j} < 0` for all `n ≥ 2` and `1 ≤ k ≤ n - 1`. -/
theorem main : ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 →
    ∑ j ∈ Finset.Icc 1 (n - 1), r n k j < 0 := by
  sorry

end OMA.S_mo_436512
