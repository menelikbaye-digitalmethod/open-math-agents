import OMAStatements.S_oeis_a074399

-- Reduction oeis-a074399.R1 of A074399: a(n) is the largest prime divisor of n(n+1).
-- Credit: @hafidh561
-- Erdos conjectures: for every e > 0, a(n) < (log n)^(2+e) infinitely often, while
-- a(n) < (log n)^(2-e) only finitely often.
-- Split: both clauses are monotone in epsilon for n >= 3 (the logarithm is >= 1 there, and
-- the only excluded point n = 2 is handled separately), so it suffices to settle the range
-- 0 < e <= 1. The cases e > 1 are proved here from the two hypotheses below.
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.

namespace OMA.R_oeis_a074399_R1

lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) hn3
  rw [Real.le_log_iff_exp_le hpos]
  linarith [Real.exp_one_lt_three]

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Set.Infinite {n : ℕ | 2 ≤ n ∧
      (OMA.S_oeis_a074399.largestPrimeFactor (n * (n + 1)) : ℝ) < (Real.log (n : ℝ)) ^ (2 + ε)}

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Set.Finite {n : ℕ | 2 ≤ n ∧
      (OMA.S_oeis_a074399.largestPrimeFactor (n * (n + 1)) : ℝ) < (Real.log (n : ℝ)) ^ (2 - ε)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074399.main := by
  intro h1 h2 ε hε
  by_cases hle : ε ≤ 1
  · exact ⟨h1 ε hε hle, h2 ε hε hle⟩
  · push_neg at hle
    constructor
    · refine Set.Infinite.mono ?_ ((h1 1 one_pos le_rfl).diff (Set.finite_singleton 2))
      rintro n ⟨⟨hn2, hlt⟩, hnne⟩
      have hn : n ≠ 2 := by simpa using hnne
      have hn3 : 3 ≤ n := by omega
      have hlog : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
      have hexp : 2 + 1 ≤ 2 + ε := by linarith
      exact ⟨hn2, lt_of_lt_of_le hlt (Real.rpow_le_rpow_of_exponent_le hlog hexp)⟩
    · refine Set.Finite.subset ((h2 1 one_pos le_rfl).union (Set.finite_singleton 2)) ?_
      rintro n ⟨hn2, hlt⟩
      by_cases hn : n = 2
      · exact Or.inr (by simp [hn])
      · left
        have hn3 : 3 ≤ n := by omega
        have hlog : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
        have hexp : 2 - ε ≤ 2 - 1 := by linarith
        exact ⟨hn2, lt_of_lt_of_le hlt (Real.rpow_le_rpow_of_exponent_le hlog hexp)⟩

end OMA.R_oeis_a074399_R1
