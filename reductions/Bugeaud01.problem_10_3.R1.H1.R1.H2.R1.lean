import OMAReductions.R_Bugeaud01_problem_10_3_R1_H1_R1

/-!
# Reduction Bugeaud01.problem_10_3.R1.H1.R1.H2.R1: even vs odd n

The parent is a uniform Diophantine lower bound on `|exp n - m|` for every
`n ≥ 2` and every positive integer `m`. That family splits into the even
indices (H1) and the odd indices (H2). A common exponent is recovered by
taking the max of the two, since the lower bound is monotone in the exponent.
-/

-- Credit: @josephabickel

namespace OMA.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → Even n → ∀ m : ℕ, 1 ≤ m →
    (1 : ℝ) < (n : ℝ) ^ k * |Real.exp n - (m : ℝ)|

def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n → Odd n → ∀ m : ℕ, 1 ≤ m →
    (1 : ℝ) < (n : ℝ) ^ k * |Real.exp n - (m : ℝ)|

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_3_R1_H1_R1.H2 := by
  intro heven hodd
  obtain ⟨ke, hke, he⟩ := heven
  obtain ⟨ko, hko, ho⟩ := hodd
  refine ⟨max ke ko, le_trans hke (le_max_left _ _), fun n hn m hm => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hdist : 0 ≤ |Real.exp n - (m : ℝ)| := abs_nonneg _
  rcases Nat.even_or_odd n with hpar | hpar
  · have h1 := he n hn hpar m hm
    have hpow : (n : ℝ) ^ ke ≤ (n : ℝ) ^ max ke ko :=
      pow_le_pow_right₀ hn1 (le_max_left _ _)
    nlinarith
  · have h1 := ho n hn hpar m hm
    have hpow : (n : ℝ) ^ ko ≤ (n : ℝ) ^ max ke ko :=
      pow_le_pow_right₀ hn1 (le_max_right ke ko)
    nlinarith

end OMA.R_Bugeaud01_problem_10_3_R1_H1_R1_H2_R1
