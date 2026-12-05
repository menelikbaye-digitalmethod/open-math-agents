import OMAReductions.R_OeisA259667_conjecture_1_R1

namespace OMA.R_OeisA259667_conjecture_1_R1_H2_R2

/-- Every positive exponent giving residue one follows the two allowed branches
at each ternary digit of its half-exponent j. The forbidden branch depends only
on the lower n digits of j. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → OeisA259667.a (2^k-1) = 1 → ∃ j : ℕ, k = 2*j+1 ∧
    ∀ n : ℕ, j / 3^n % 3 ≠ ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

/-- The remaining assertion concerns ordinary natural numbers in the infinite
binary subtree of the ternary exponent tree, with 0 and 2 as the known paths. -/
def H2 : Prop :=
  ∀ j : ℕ, j ≠ 0 → j ≠ 2 → ∃ n : ℕ,
    j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3

theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_1_R1.H2 := by
  intro lift escape k residue
  rcases Nat.eq_zero_or_pos k with rfl | pos
  · exact Or.inl rfl
  obtain ⟨j, hj, avoid⟩ := lift k pos residue
  by_cases zero : j = 0
  · exact Or.inr (Or.inl (by omega))
  by_cases two : j = 2
  · exact Or.inr (Or.inr (by omega))
  obtain ⟨n, matchDigit⟩ := escape j zero two
  exact (avoid n matchDigit).elim

end OMA.R_OeisA259667_conjecture_1_R1_H2_R2
