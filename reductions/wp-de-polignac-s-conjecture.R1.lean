import OMAStatements.S_wp_de_polignac_s_conjecture

-- Credit: @Oceanswave
/-! Reduces de Polignac's conjecture (`wp-de-polignac-s-conjecture`) to an unbounded witness
formulation over positive half-gaps `k ≥ 1` (`n = 2k`) restricted to odd lower primes `p % 2 = 1`,
filtering out all intermediate even numbers so primality exclusion is only required at the `k - 1`
odd interior offsets `p + 2j` (`1 ≤ j < k`). -/

namespace OMA.R_wp_de_polignac_s_conjecture_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p % 2 = 1 ∧ p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p + 2 * j).Prime) →
  (∀ n : ℕ, 0 < n → Even n →
    {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ p % 2 = 1 ∧ p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ j : ℕ, 1 ≤ j → j < k → ¬ (p + 2 * j).Prime

theorem main : H1 → H2 → type_of% @OMA.S_wp_de_polignac_s_conjecture.main := fun h1 h2 => h1 h2

end OMA.R_wp_de_polignac_s_conjecture_R1
