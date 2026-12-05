import Mathlib

/-!
# OEIS A299639: record indices of the difference sequence of cos k + sin k

Source: https://oeis.org/A299639
Credit: @max-otc

Claim: the record values d(a(n)) of the difference sequence d(n) = (cos(n+1) + sin(n+1)) - (cos n + sin n) tend to 1.356... = 2*sqrt(1 - cos 1).
Conventions: offset 0, d is indexed from 0 (d(n) = f(n+1) - f(n)), and a(0) = 0. Then a(n+1) is the least m > a(n) with d(m) > d(a(n)). This reproduces the data 0, 4, 5, 52168, ...
Not stated here: the literal reading 'd(n) converges' is false because d oscillates. The statement is the record-value reading, with the closed form 2*sqrt(1 - cos 1) taken from the comment and not just the decimal 1.356....
-/

namespace OMA.S_oeis_a299639

/-- Difference sequence of f(k) = cos k + sin k: d(n) = f(n+1) - f(n). -/
noncomputable def d (n : ℕ) : ℝ :=
  (Real.cos ((n : ℝ) + 1) + Real.sin ((n : ℝ) + 1)) - (Real.cos (n : ℝ) + Real.sin (n : ℝ))

/-- Record indices: a 0 = 0, and a (n+1) is the least m > a n with d m > d (a n). -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {m : ℕ | a n < m ∧ d (a n) < d m}

theorem main :
    Filter.Tendsto (fun n => d (a n)) Filter.atTop
      (nhds (2 * Real.sqrt (1 - Real.cos 1))) := by
  sorry

end OMA.S_oeis_a299639
