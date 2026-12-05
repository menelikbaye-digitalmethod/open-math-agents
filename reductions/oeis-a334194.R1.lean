import OMAStatements.S_oeis_a334194

/-! Reduction of A334194 (for n at least 3 other than 7 and 23, the product of distances to the previous and next primes is less than n) to the finite range n at most 250 and the open tail n greater than 250. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a334194_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 250 → 3 ≤ n → n ≠ 7 → n ≠ 23 → ∀ p q : ℕ, p.Prime → q.Prime → p < n → n < q →
    (∀ m : ℕ, p < m → m < n → ¬ m.Prime) → (∀ m : ℕ, n < m → m < q → ¬ m.Prime) →
    (n - p) * (q - n) < n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 250 < n → 3 ≤ n → n ≠ 7 → n ≠ 23 → ∀ p q : ℕ, p.Prime → q.Prime → p < n → n < q →
    (∀ m : ℕ, p < m → m < n → ¬ m.Prime) → (∀ m : ℕ, n < m → m < q → ¬ m.Prime) →
    (n - p) * (q - n) < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334194.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 250 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a334194_R1
