import OMAReductions.R_oeis_a003327_R1

-- Reduction oeis-a003327.R1.H1.R1 of step oeis-a003327.R1.H1: split the even core at 7373170280034
-- Credit: @joe-salamy-2

namespace OMA.R_oeis_a003327_R1_H1_R1

/-- The finite range: every even `n` up to `7373170280034` (proved by explicit witnesses). -/
def H1 : Prop :=
  ∀ n : ℕ, 7373170279914 < n → n % 2 = 0 →
    (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → n ≤ 7373170280034 →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n / 2 = m^3 + k^3 + 3*(m*u^2 + k*v^2)

/-- The remaining range: the even, primitive targets above the finite window. -/
def H2 : Prop :=
  ∀ n : ℕ, 7373170279914 < n → n % 2 = 0 →
    (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → 7373170280034 < n →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n / 2 = m^3 + k^3 + 3*(m*u^2 + k*v^2)

theorem main : H1 → H2 → OMA.R_oeis_a003327_R1.H1 := by
  intro h1 h2 n c0 c1 c2
  by_cases h : n ≤ 7373170280034
  · exact h1 n c0 c1 c2 h
  · exact h2 n c0 c1 c2 (by omega)

end OMA.R_oeis_a003327_R1_H1_R1
